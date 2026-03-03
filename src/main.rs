//! Verdict — A CDCL SAT solver written to be read.
//!
//! Usage: verdict [--verify] <input.cnf>
//!
//! Reads a DIMACS CNF file and determines whether the formula is satisfiable.
//! If satisfiable, prints the satisfying assignment.
//! With --verify, also checks that the model satisfies every clause.

use std::env;
use std::process;
use std::time::Instant;

use verdict::parser;
use verdict::solver::Solver;
use verdict::types::{Literal, SolveResult};

/// Verify that a model satisfies every clause in the formula.
fn verify_model(model: &[bool], clauses: &[Vec<Literal>]) -> bool {
    for (i, clause) in clauses.iter().enumerate() {
        let satisfied = clause.iter().any(|&lit| {
            let var_idx = lit.variable().id() as usize - 1;
            if lit.is_positive() {
                model[var_idx]
            } else {
                !model[var_idx]
            }
        });
        if !satisfied {
            eprintln!(
                "c VERIFICATION FAILED: clause {} is not satisfied",
                i + 1
            );
            return false;
        }
    }
    true
}

fn main() {
    let args: Vec<String> = env::args().collect();

    let mut verify = false;
    let mut path = None;

    for arg in &args[1..] {
        if arg == "--verify" {
            verify = true;
        } else if path.is_none() {
            path = Some(arg.as_str());
        }
    }

    let path = match path {
        Some(p) => p,
        None => {
            eprintln!("Usage: verdict [--verify] <input.cnf>");
            eprintln!();
            eprintln!("Reads a DIMACS CNF file and determines satisfiability.");
            eprintln!("  --verify   Check that the model satisfies all clauses");
            process::exit(1);
        }
    };

    // Parse the input file.
    let formula = match parser::parse_file(path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("Error parsing {}: {}", path, e);
            process::exit(1);
        }
    };

    eprintln!("c Verdict — CDCL SAT Solver");
    eprintln!(
        "c {} variables, {} clauses",
        formula.num_vars,
        formula.clauses.len()
    );

    // Keep a copy of clauses for verification if needed.
    let clauses_for_verify = if verify {
        Some(formula.clauses.clone())
    } else {
        None
    };

    // Solve.
    let start = Instant::now();
    let mut solver = Solver::new(formula.num_vars, formula.clauses);
    let result = solver.solve();
    let elapsed = start.elapsed();

    // Print result.
    println!("{}", result);

    // Print statistics to stderr.
    eprintln!("c");
    eprintln!("c Decisions:      {}", solver.stats.decisions);
    eprintln!("c Propagations:   {}", solver.stats.propagations);
    eprintln!("c Conflicts:      {}", solver.stats.conflicts);
    eprintln!("c Learned clauses:{}", solver.stats.learned_clauses);
    eprintln!("c Restarts:       {}", solver.stats.restarts);
    eprintln!("c Time:           {:.3}s", elapsed.as_secs_f64());

    // Verify model if requested.
    if let (SolveResult::Satisfiable(ref model), Some(ref clauses)) =
        (&result, &clauses_for_verify)
    {
        if verify_model(model, clauses) {
            eprintln!("c Model verified: all clauses satisfied");
        } else {
            eprintln!("c MODEL VERIFICATION FAILED");
            process::exit(1);
        }
    }

    match result {
        SolveResult::Satisfiable(_) => process::exit(10), // SAT competition convention
        SolveResult::Unsatisfiable => process::exit(20),
    }
}
