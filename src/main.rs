//! Verdict — A CDCL SAT solver written to be read.
//!
//! Usage: verdict <input.cnf>
//!
//! Reads a DIMACS CNF file and determines whether the formula is satisfiable.
//! If satisfiable, prints the satisfying assignment.

use std::env;
use std::process;
use std::time::Instant;

use verdict::parser;
use verdict::solver::Solver;
use verdict::types::SolveResult;

fn main() {
    let args: Vec<String> = env::args().collect();

    if args.len() < 2 {
        eprintln!("Usage: verdict <input.cnf>");
        eprintln!();
        eprintln!("Reads a DIMACS CNF file and determines satisfiability.");
        process::exit(1);
    }

    let path = &args[1];

    // Parse the input file.
    let formula = match parser::parse_file(path) {
        Ok(f) => f,
        Err(e) => {
            eprintln!("Error parsing {}: {}", path, e);
            process::exit(1);
        }
    };

    eprintln!(
        "c Verdict — CDCL SAT Solver",
    );
    eprintln!(
        "c {} variables, {} clauses",
        formula.num_vars, formula.clauses.len()
    );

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

    match result {
        SolveResult::Satisfiable(_) => process::exit(10), // SAT competition convention
        SolveResult::Unsatisfiable => process::exit(20),
    }
}
