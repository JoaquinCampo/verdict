//! DIMACS CNF parser.
//!
//! Parses the standard DIMACS CNF format used by the SAT competition and most
//! SAT benchmarks. The format looks like this:
//!
//! ```text
//! c This is a comment
//! p cnf 3 2
//! 1 -2 3 0
//! -1 2 0
//! ```
//!
//! - Lines starting with `c` are comments.
//! - The `p cnf <vars> <clauses>` line declares the problem.
//! - Clause lines contain space-separated signed integers, terminated by `0`.
//! - A clause may span multiple lines (the `0` terminator is what matters).

use std::fmt;
use std::fs;
use std::path::Path;

use crate::types::Literal;

// ---------------------------------------------------------------------------
// ParseError
// ---------------------------------------------------------------------------

/// Errors that can occur while parsing a DIMACS CNF file.
#[derive(Debug, PartialEq, Eq)]
pub enum ParseError {
    /// No `p cnf ...` problem line found.
    MissingProblemLine,
    /// The problem line is malformed.
    InvalidProblemLine(String),
    /// A literal value is out of range or zero where it shouldn't be.
    InvalidLiteral { line: usize, token: String },
    /// A literal references a variable larger than the declared count.
    VariableOutOfRange { line: usize, var: u32, max: usize },
    /// More clauses were found than declared.
    TooManyClauses { expected: usize, found: usize },
    /// Fewer clauses were found than declared.
    TooFewClauses { expected: usize, found: usize },
    /// Multiple problem lines found.
    DuplicateProblemLine(usize),
    /// Could not read the file.
    IoError(String),
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParseError::MissingProblemLine => {
                write!(f, "missing problem line (expected 'p cnf <vars> <clauses>')")
            }
            ParseError::InvalidProblemLine(line) => {
                write!(f, "invalid problem line: '{}'", line)
            }
            ParseError::InvalidLiteral { line, token } => {
                write!(f, "line {}: invalid literal '{}'", line, token)
            }
            ParseError::VariableOutOfRange { line, var, max } => {
                write!(
                    f,
                    "line {}: variable {} exceeds declared maximum of {}",
                    line, var, max
                )
            }
            ParseError::TooManyClauses { expected, found } => {
                write!(
                    f,
                    "too many clauses: expected {}, found {}",
                    expected, found
                )
            }
            ParseError::TooFewClauses { expected, found } => {
                write!(
                    f,
                    "too few clauses: expected {}, found {}",
                    expected, found
                )
            }
            ParseError::DuplicateProblemLine(line) => {
                write!(f, "line {}: duplicate problem line", line)
            }
            ParseError::IoError(msg) => {
                write!(f, "I/O error: {}", msg)
            }
        }
    }
}

impl std::error::Error for ParseError {}

// ---------------------------------------------------------------------------
// Formula
// ---------------------------------------------------------------------------

/// A parsed CNF formula from a DIMACS file.
///
/// This is the raw parsed representation — it stores clauses as vectors of
/// literals rather than using the solver's internal clause database.
#[derive(Debug)]
pub struct Formula {
    /// Number of variables declared in the problem line.
    pub num_vars: usize,
    /// Number of clauses declared in the problem line.
    pub num_clauses: usize,
    /// The clauses, each as a vector of literals.
    pub clauses: Vec<Vec<Literal>>,
}

// ---------------------------------------------------------------------------
// Parsing
// ---------------------------------------------------------------------------

/// Parse a DIMACS CNF string into a [`Formula`].
///
/// # Errors
/// Returns a [`ParseError`] if the input is malformed.
pub fn parse(input: &str) -> Result<Formula, ParseError> {
    let mut num_vars: Option<usize> = None;
    let mut num_clauses: Option<usize> = None;
    let mut clauses: Vec<Vec<Literal>> = Vec::new();
    let mut current_clause: Vec<Literal> = Vec::new();

    for (line_idx, line) in input.lines().enumerate() {
        let line_num = line_idx + 1;
        let trimmed = line.trim();

        // Skip blank lines and comments.
        if trimmed.is_empty() || trimmed.starts_with('c') {
            continue;
        }

        // Problem line.
        if trimmed.starts_with('p') {
            if num_vars.is_some() {
                return Err(ParseError::DuplicateProblemLine(line_num));
            }

            let parts: Vec<&str> = trimmed.split_whitespace().collect();
            if parts.len() != 4 || parts[1] != "cnf" {
                return Err(ParseError::InvalidProblemLine(trimmed.to_string()));
            }

            let vars = parts[2].parse::<usize>().map_err(|_| {
                ParseError::InvalidProblemLine(trimmed.to_string())
            })?;
            let cls = parts[3].parse::<usize>().map_err(|_| {
                ParseError::InvalidProblemLine(trimmed.to_string())
            })?;

            num_vars = Some(vars);
            num_clauses = Some(cls);
            clauses.reserve(cls);
            continue;
        }

        // Clause data — requires a preceding problem line.
        let max_vars = num_vars.ok_or(ParseError::MissingProblemLine)?;
        let expected_clauses = num_clauses.unwrap(); // safe: set with num_vars

        for token in trimmed.split_whitespace() {
            let value: i32 = token.parse().map_err(|_| ParseError::InvalidLiteral {
                line: line_num,
                token: token.to_string(),
            })?;

            if value == 0 {
                // Clause terminator.
                clauses.push(std::mem::take(&mut current_clause));
                if clauses.len() > expected_clauses {
                    return Err(ParseError::TooManyClauses {
                        expected: expected_clauses,
                        found: clauses.len(),
                    });
                }
            } else {
                let var = value.unsigned_abs();
                if var as usize > max_vars {
                    return Err(ParseError::VariableOutOfRange {
                        line: line_num,
                        var,
                        max: max_vars,
                    });
                }
                current_clause.push(Literal::from_dimacs(value));
            }
        }
    }

    // If there are leftover literals without a trailing 0, treat them as one
    // final clause (some generators omit the trailing 0 on the last clause).
    if !current_clause.is_empty() {
        clauses.push(current_clause);
    }

    let expected_clauses = num_clauses.ok_or(ParseError::MissingProblemLine)?;
    let nv = num_vars.unwrap(); // safe: set with num_clauses

    if clauses.len() < expected_clauses {
        return Err(ParseError::TooFewClauses {
            expected: expected_clauses,
            found: clauses.len(),
        });
    }

    // TooManyClauses is already caught above when the trailing-0 path fires,
    // but handle the case where the last clause lacked a 0:
    if clauses.len() > expected_clauses {
        return Err(ParseError::TooManyClauses {
            expected: expected_clauses,
            found: clauses.len(),
        });
    }

    Ok(Formula {
        num_vars: nv,
        num_clauses: expected_clauses,
        clauses,
    })
}

/// Parse a DIMACS CNF file into a [`Formula`].
///
/// # Errors
/// Returns a [`ParseError`] on I/O failure or malformed content.
pub fn parse_file<P: AsRef<Path>>(path: P) -> Result<Formula, ParseError> {
    let contents =
        fs::read_to_string(path.as_ref()).map_err(|e| ParseError::IoError(e.to_string()))?;
    parse(&contents)
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // Helper: collect DIMACS values from parsed clauses for easy assertions.
    fn dimacs_clauses(formula: &Formula) -> Vec<Vec<i32>> {
        formula
            .clauses
            .iter()
            .map(|c| c.iter().map(|l| l.to_dimacs()).collect())
            .collect()
    }

    // --- Basic parsing ---

    #[test]
    fn basic_formula() {
        let input = "\
            p cnf 3 2\n\
            1 -2 3 0\n\
            -1 2 0\n";
        let f = parse(input).unwrap();
        assert_eq!(f.num_vars, 3);
        assert_eq!(f.num_clauses, 2);
        assert_eq!(dimacs_clauses(&f), vec![vec![1, -2, 3], vec![-1, 2]]);
    }

    #[test]
    fn single_literal_clauses() {
        let input = "p cnf 2 2\n1 0\n-2 0\n";
        let f = parse(input).unwrap();
        assert_eq!(dimacs_clauses(&f), vec![vec![1], vec![-2]]);
    }

    #[test]
    fn empty_clause() {
        let input = "p cnf 1 2\n0\n1 0\n";
        let f = parse(input).unwrap();
        assert_eq!(f.num_clauses, 2);
        assert_eq!(dimacs_clauses(&f), vec![vec![], vec![1]]);
    }

    // --- Comments ---

    #[test]
    fn comments_are_skipped() {
        let input = "\
            c this is a comment\n\
            c another comment\n\
            p cnf 2 1\n\
            c comment between problem line and clauses\n\
            1 -2 0\n";
        let f = parse(input).unwrap();
        assert_eq!(f.num_vars, 2);
        assert_eq!(dimacs_clauses(&f), vec![vec![1, -2]]);
    }

    // --- Whitespace handling ---

    #[test]
    fn extra_whitespace() {
        let input = "  p   cnf   3   2  \n  1  -2   3   0  \n  -1   2   0  \n";
        let f = parse(input).unwrap();
        assert_eq!(dimacs_clauses(&f), vec![vec![1, -2, 3], vec![-1, 2]]);
    }

    #[test]
    fn blank_lines() {
        let input = "\n\np cnf 2 1\n\n1 -2 0\n\n";
        let f = parse(input).unwrap();
        assert_eq!(dimacs_clauses(&f), vec![vec![1, -2]]);
    }

    // --- Multi-line clauses ---

    #[test]
    fn clause_spanning_multiple_lines() {
        let input = "\
            p cnf 4 1\n\
            1 -2\n\
            3 -4 0\n";
        let f = parse(input).unwrap();
        assert_eq!(dimacs_clauses(&f), vec![vec![1, -2, 3, -4]]);
    }

    #[test]
    fn multiple_clauses_on_one_line() {
        let input = "p cnf 2 2\n1 0 -2 0\n";
        let f = parse(input).unwrap();
        assert_eq!(dimacs_clauses(&f), vec![vec![1], vec![-2]]);
    }

    // --- Trailing 0 omission ---

    #[test]
    fn last_clause_without_trailing_zero() {
        let input = "p cnf 2 2\n1 -2 0\n2 1\n";
        let f = parse(input).unwrap();
        assert_eq!(dimacs_clauses(&f), vec![vec![1, -2], vec![2, 1]]);
    }

    // --- Error cases ---

    #[test]
    fn missing_problem_line() {
        let input = "1 -2 0\n";
        let err = parse(input).unwrap_err();
        assert_eq!(err, ParseError::MissingProblemLine);
    }

    #[test]
    fn invalid_problem_line_bad_format() {
        let input = "p sat 3 2\n";
        let err = parse(input).unwrap_err();
        assert!(matches!(err, ParseError::InvalidProblemLine(_)));
    }

    #[test]
    fn invalid_problem_line_missing_fields() {
        let input = "p cnf 3\n";
        let err = parse(input).unwrap_err();
        assert!(matches!(err, ParseError::InvalidProblemLine(_)));
    }

    #[test]
    fn invalid_problem_line_non_numeric() {
        let input = "p cnf abc 2\n";
        let err = parse(input).unwrap_err();
        assert!(matches!(err, ParseError::InvalidProblemLine(_)));
    }

    #[test]
    fn duplicate_problem_line() {
        let input = "p cnf 2 1\np cnf 3 2\n1 0\n";
        let err = parse(input).unwrap_err();
        assert!(matches!(err, ParseError::DuplicateProblemLine(2)));
    }

    #[test]
    fn invalid_literal_token() {
        let input = "p cnf 2 1\n1 abc 0\n";
        let err = parse(input).unwrap_err();
        assert!(matches!(
            err,
            ParseError::InvalidLiteral {
                line: 2,
                token: _
            }
        ));
    }

    #[test]
    fn variable_out_of_range() {
        let input = "p cnf 2 1\n1 3 0\n";
        let err = parse(input).unwrap_err();
        assert_eq!(
            err,
            ParseError::VariableOutOfRange {
                line: 2,
                var: 3,
                max: 2
            }
        );
    }

    #[test]
    fn too_many_clauses() {
        let input = "p cnf 2 1\n1 0\n-2 0\n";
        let err = parse(input).unwrap_err();
        assert!(matches!(
            err,
            ParseError::TooManyClauses {
                expected: 1,
                found: 2
            }
        ));
    }

    #[test]
    fn too_few_clauses() {
        let input = "p cnf 2 3\n1 0\n";
        let err = parse(input).unwrap_err();
        assert!(matches!(
            err,
            ParseError::TooFewClauses {
                expected: 3,
                found: 1
            }
        ));
    }

    // --- Edge cases ---

    #[test]
    fn zero_clauses() {
        let input = "p cnf 5 0\n";
        let f = parse(input).unwrap();
        assert_eq!(f.num_vars, 5);
        assert_eq!(f.num_clauses, 0);
        assert!(f.clauses.is_empty());
    }

    #[test]
    fn zero_vars_zero_clauses() {
        let input = "p cnf 0 0\n";
        let f = parse(input).unwrap();
        assert_eq!(f.num_vars, 0);
        assert_eq!(f.num_clauses, 0);
        assert!(f.clauses.is_empty());
    }

    #[test]
    fn negative_variable_out_of_range() {
        let input = "p cnf 2 1\n-3 0\n";
        let err = parse(input).unwrap_err();
        assert_eq!(
            err,
            ParseError::VariableOutOfRange {
                line: 2,
                var: 3,
                max: 2
            }
        );
    }

    #[test]
    fn parse_file_not_found() {
        let err = parse_file("/nonexistent/path.cnf").unwrap_err();
        assert!(matches!(err, ParseError::IoError(_)));
    }

    #[test]
    fn display_errors() {
        // Ensure Display impl doesn't panic and produces reasonable messages.
        let errors = vec![
            ParseError::MissingProblemLine,
            ParseError::InvalidProblemLine("p bad".into()),
            ParseError::InvalidLiteral { line: 1, token: "abc".into() },
            ParseError::VariableOutOfRange { line: 2, var: 5, max: 3 },
            ParseError::TooManyClauses { expected: 1, found: 2 },
            ParseError::TooFewClauses { expected: 3, found: 1 },
            ParseError::DuplicateProblemLine(4),
            ParseError::IoError("file not found".into()),
        ];
        for err in &errors {
            let msg = format!("{}", err);
            assert!(!msg.is_empty());
        }
    }

    #[test]
    fn realistic_formula() {
        // A small 3-SAT instance: (x1 ∨ ¬x2 ∨ x3) ∧ (¬x1 ∨ x2 ∨ ¬x3) ∧ (x2 ∨ x3 ∨ x4)
        let input = "\
            c A small 3-SAT test instance\n\
            c Generated for testing\n\
            p cnf 4 3\n\
            1 -2 3 0\n\
            -1 2 -3 0\n\
            2 3 4 0\n";
        let f = parse(input).unwrap();
        assert_eq!(f.num_vars, 4);
        assert_eq!(f.num_clauses, 3);
        assert_eq!(
            dimacs_clauses(&f),
            vec![vec![1, -2, 3], vec![-1, 2, -3], vec![2, 3, 4]]
        );
    }
}
