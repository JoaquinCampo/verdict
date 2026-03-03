//! Core types for the SAT solver.
//!
//! A SAT solver works with Boolean formulas in Conjunctive Normal Form (CNF):
//!
//!   (x₁ ∨ ¬x₂ ∨ x₃) ∧ (¬x₁ ∨ x₂) ∧ (x₂ ∨ ¬x₃)
//!
//! Each parenthesized group is a **clause** — a disjunction of **literals**.
//! A literal is a **variable** that's either positive (x₁) or negative (¬x₁).
//! The solver asks: is there an assignment of true/false to every variable
//! that makes *all* clauses true simultaneously?

use std::fmt;
use std::ops::Not;

// ---------------------------------------------------------------------------
// Variable
// ---------------------------------------------------------------------------

/// A Boolean variable, identified by a positive integer.
///
/// Variables are 1-indexed to match the DIMACS convention: variable 1 is the
/// first variable, variable 2 is the second, and so on. There is no variable 0.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Variable(u32);

impl Variable {
    /// Create a variable from a 1-indexed identifier.
    ///
    /// # Panics
    /// Panics if `id` is 0 (DIMACS variables are 1-indexed).
    pub fn new(id: u32) -> Self {
        assert!(id > 0, "Variable IDs are 1-indexed; 0 is not valid");
        Variable(id)
    }

    /// The 1-indexed identifier of this variable.
    pub fn id(self) -> u32 {
        self.0
    }

    /// Convert to a 0-indexed array position.
    /// Variable 1 → index 0, variable 2 → index 1, etc.
    pub fn index(self) -> usize {
        (self.0 - 1) as usize
    }

    /// Create the positive literal of this variable.
    pub fn positive(self) -> Literal {
        Literal::positive(self)
    }

    /// Create the negative literal of this variable.
    pub fn negative(self) -> Literal {
        Literal::negative(self)
    }
}

impl fmt::Debug for Variable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "x{}", self.0)
    }
}

impl fmt::Display for Variable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "x{}", self.0)
    }
}

// ---------------------------------------------------------------------------
// Literal
// ---------------------------------------------------------------------------

/// A literal is a variable with a polarity: positive (x) or negative (¬x).
///
/// Internally, we use a compact encoding: literal = 2 * variable_index + sign,
/// where sign is 0 for positive and 1 for negative. This lets us use the
/// literal's value directly as an array index — a critical optimization for
/// the watched-literal scheme.
///
/// For variable 1:  positive literal = 2*0 + 0 = 0,  negative = 2*0 + 1 = 1
/// For variable 2:  positive literal = 2*1 + 0 = 2,  negative = 2*1 + 1 = 3
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Literal(u32);

impl Literal {
    /// Create a positive literal for the given variable.
    pub fn positive(var: Variable) -> Self {
        Literal(var.index() as u32 * 2)
    }

    /// Create a negative literal for the given variable.
    pub fn negative(var: Variable) -> Self {
        Literal(var.index() as u32 * 2 + 1)
    }

    /// Create a literal from a DIMACS-format signed integer.
    /// Positive integer → positive literal, negative → negative literal.
    ///
    /// # Panics
    /// Panics if `dimacs_lit` is 0.
    pub fn from_dimacs(dimacs_lit: i32) -> Self {
        assert!(dimacs_lit != 0, "DIMACS literal 0 is not valid");
        let var = Variable::new(dimacs_lit.unsigned_abs());
        if dimacs_lit > 0 {
            Literal::positive(var)
        } else {
            Literal::negative(var)
        }
    }

    /// Convert back to DIMACS-format signed integer.
    pub fn to_dimacs(self) -> i32 {
        let var_id = self.variable().id() as i32;
        if self.is_positive() {
            var_id
        } else {
            -var_id
        }
    }

    /// The underlying variable.
    pub fn variable(self) -> Variable {
        Variable::new((self.0 / 2) as u32 + 1)
    }

    /// Whether this literal is positive (un-negated).
    pub fn is_positive(self) -> bool {
        self.0 % 2 == 0
    }

    /// Whether this literal is negative (negated).
    pub fn is_negative(self) -> bool {
        self.0 % 2 == 1
    }

    /// The compact index for this literal (used for array indexing).
    pub fn index(self) -> usize {
        self.0 as usize
    }

    /// The negation of this literal.
    pub fn negated(self) -> Literal {
        Literal(self.0 ^ 1)
    }
}

impl Not for Literal {
    type Output = Literal;
    fn not(self) -> Literal {
        self.negated()
    }
}

impl fmt::Debug for Literal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_positive() {
            write!(f, "x{}", self.variable().id())
        } else {
            write!(f, "¬x{}", self.variable().id())
        }
    }
}

impl fmt::Display for Literal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_positive() {
            write!(f, "x{}", self.variable().id())
        } else {
            write!(f, "¬x{}", self.variable().id())
        }
    }
}

// ---------------------------------------------------------------------------
// LiftedBool (three-valued logic)
// ---------------------------------------------------------------------------

/// A three-valued Boolean: True, False, or Undefined.
///
/// During solving, variables start Undefined and get assigned True or False.
/// This type represents that partial knowledge.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LiftedBool {
    True,
    False,
    Undefined,
}

impl LiftedBool {
    /// Whether a literal is satisfied under a given assignment to its variable.
    pub fn satisfies(self, lit: Literal) -> LiftedBool {
        match self {
            LiftedBool::True => {
                if lit.is_positive() {
                    LiftedBool::True
                } else {
                    LiftedBool::False
                }
            }
            LiftedBool::False => {
                if lit.is_positive() {
                    LiftedBool::False
                } else {
                    LiftedBool::True
                }
            }
            LiftedBool::Undefined => LiftedBool::Undefined,
        }
    }
}

// ---------------------------------------------------------------------------
// ClauseRef — a handle to a clause in the database
// ---------------------------------------------------------------------------

/// A reference to a clause in the clause database.
///
/// This is an opaque handle — you use it to look up the actual clause data.
/// Having an indirection like this (rather than storing clauses inline) is
/// important because clauses are shared: the watched-literal lists, the trail,
/// and the conflict analyzer all need to refer to the same clause.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ClauseRef(pub(crate) u32);

impl ClauseRef {
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

// ---------------------------------------------------------------------------
// Clause
// ---------------------------------------------------------------------------

/// A clause is a disjunction (OR) of literals.
///
/// For a clause to be satisfied, at least one of its literals must be true.
/// For a clause to be in conflict, *all* of its literals must be false.
///
/// The first two literals in `lits` are the "watched" literals — this is part
/// of the two-watched-literal scheme that makes unit propagation efficient.
/// See the propagation module for details.
#[derive(Clone, Debug)]
pub struct Clause {
    /// The literals in this clause. The first two are watched.
    pub lits: Vec<Literal>,
    /// Whether this clause was learned during conflict analysis
    /// (as opposed to being part of the original formula).
    pub learned: bool,
    /// The Literal Block Distance (LBD) — the number of distinct decision
    /// levels among the literals. Lower LBD clauses are more useful and
    /// are protected from deletion. Only meaningful for learned clauses.
    pub lbd: u32,
}

impl Clause {
    /// Create a new clause from a list of literals.
    pub fn new(lits: Vec<Literal>, learned: bool) -> Self {
        Clause {
            lits,
            learned,
            lbd: 0,
        }
    }

    /// Number of literals in this clause.
    pub fn len(&self) -> usize {
        self.lits.len()
    }

    /// Whether the clause is empty (always falsified — indicates UNSAT).
    pub fn is_empty(&self) -> bool {
        self.lits.is_empty()
    }

    /// Whether this is a unit clause (exactly one literal).
    pub fn is_unit(&self) -> bool {
        self.lits.len() == 1
    }
}

impl fmt::Display for Clause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "(")?;
        for (i, lit) in self.lits.iter().enumerate() {
            if i > 0 {
                write!(f, " ∨ ")?;
            }
            write!(f, "{}", lit)?;
        }
        write!(f, ")")
    }
}

// ---------------------------------------------------------------------------
// SolveResult
// ---------------------------------------------------------------------------

/// The result of solving a SAT instance.
#[derive(Debug)]
pub enum SolveResult {
    /// The formula is satisfiable. Contains the satisfying assignment:
    /// `assignment[i]` is the value of variable `i+1`.
    Satisfiable(Vec<bool>),
    /// The formula is unsatisfiable — no assignment can make all clauses true.
    Unsatisfiable,
}

impl fmt::Display for SolveResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SolveResult::Satisfiable(assignment) => {
                writeln!(f, "s SATISFIABLE")?;
                write!(f, "v")?;
                for (i, &val) in assignment.iter().enumerate() {
                    let var_id = (i + 1) as i32;
                    write!(f, " {}", if val { var_id } else { -var_id })?;
                }
                write!(f, " 0")
            }
            SolveResult::Unsatisfiable => {
                write!(f, "s UNSATISFIABLE")
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn variable_basics() {
        let v = Variable::new(3);
        assert_eq!(v.id(), 3);
        assert_eq!(v.index(), 2);
    }

    #[test]
    #[should_panic]
    fn variable_zero_panics() {
        Variable::new(0);
    }

    #[test]
    fn literal_encoding() {
        let v1 = Variable::new(1);
        let pos = v1.positive();
        let neg = v1.negative();

        assert!(pos.is_positive());
        assert!(neg.is_negative());
        assert_eq!(pos.variable(), v1);
        assert_eq!(neg.variable(), v1);
        assert_eq!(pos.negated(), neg);
        assert_eq!(neg.negated(), pos);
        assert_eq!(!pos, neg);
    }

    #[test]
    fn literal_dimacs_roundtrip() {
        for &d in &[1, -1, 2, -2, 100, -100] {
            let lit = Literal::from_dimacs(d);
            assert_eq!(lit.to_dimacs(), d);
        }
    }

    #[test]
    fn literal_index_compactness() {
        // Literals for variables 1..=3 should have indices 0..=5
        let v1 = Variable::new(1);
        let v2 = Variable::new(2);
        let v3 = Variable::new(3);
        assert_eq!(v1.positive().index(), 0);
        assert_eq!(v1.negative().index(), 1);
        assert_eq!(v2.positive().index(), 2);
        assert_eq!(v2.negative().index(), 3);
        assert_eq!(v3.positive().index(), 4);
        assert_eq!(v3.negative().index(), 5);
    }

    #[test]
    fn lifted_bool_satisfies() {
        let v = Variable::new(1);
        let pos = v.positive();
        let neg = v.negative();

        assert_eq!(LiftedBool::True.satisfies(pos), LiftedBool::True);
        assert_eq!(LiftedBool::True.satisfies(neg), LiftedBool::False);
        assert_eq!(LiftedBool::False.satisfies(pos), LiftedBool::False);
        assert_eq!(LiftedBool::False.satisfies(neg), LiftedBool::True);
        assert_eq!(LiftedBool::Undefined.satisfies(pos), LiftedBool::Undefined);
    }

    #[test]
    fn clause_display() {
        let c = Clause::new(
            vec![
                Literal::from_dimacs(1),
                Literal::from_dimacs(-2),
                Literal::from_dimacs(3),
            ],
            false,
        );
        assert_eq!(format!("{}", c), "(x1 ∨ ¬x2 ∨ x3)");
    }
}
