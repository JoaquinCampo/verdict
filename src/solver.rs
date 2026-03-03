//! The CDCL solver — the main solving loop.
//!
//! This is where everything comes together. The solver loop is:
//!
//! ```text
//! while not all variables assigned:
//!     1. Propagate (BCP) — deduce forced assignments
//!     2. If conflict:
//!        a. At level 0? → UNSAT (no decisions to undo)
//!        b. Analyze conflict → learn a clause
//!        c. Backtrack to the appropriate level
//!        d. Continue (the learned clause will immediately propagate)
//!     3. If no conflict:
//!        a. Maybe restart?
//!        b. Pick an unassigned variable (VSIDS) → decide
//! ```
//!
//! The solver maintains several components:
//! - **Trail**: the current partial assignment
//! - **Clause DB**: all clauses (original + learned) with watch lists
//! - **VSIDS scores**: activity-based branching heuristic
//! - **Restart scheduler**: when to restart the search

use crate::clause_db::{ClauseDB, Watch};
use crate::trail::{Reason, Trail};
use crate::types::{Clause, ClauseRef, LiftedBool, Literal, SolveResult, Variable};

// ---------------------------------------------------------------------------
// Statistics
// ---------------------------------------------------------------------------

/// Solver statistics — useful for understanding solver behavior.
#[derive(Debug, Default)]
pub struct Stats {
    pub decisions: u64,
    pub propagations: u64,
    pub conflicts: u64,
    pub learned_clauses: u64,
    pub restarts: u64,
}

// ---------------------------------------------------------------------------
// Solver
// ---------------------------------------------------------------------------

/// The CDCL SAT solver.
pub struct Solver {
    /// Number of variables in the problem.
    num_vars: usize,

    /// The assignment trail.
    trail: Trail,

    /// The clause database (original + learned clauses).
    clause_db: ClauseDB,

    /// VSIDS activity scores for each variable.
    /// Higher score → variable is more "active" in recent conflicts.
    activity: Vec<f64>,

    /// VSIDS score increment — doubles periodically to decay old scores.
    var_inc: f64,

    /// Order heap: variables sorted by activity (descending).
    /// We use a simple sorted list instead of a proper heap for clarity.
    order: Vec<Variable>,

    /// Solver statistics.
    pub stats: Stats,

    /// Restart threshold — number of conflicts before next restart.
    restart_threshold: u64,

    /// Number of conflicts since last restart.
    conflicts_since_restart: u64,

    /// Set to true if a contradiction is found during initialization
    /// (e.g., conflicting unit clauses). Checked at the start of solve().
    contradicted: bool,
}

impl Solver {
    /// Create a new solver for a problem with `num_vars` variables
    /// and the given clauses (as vectors of literals).
    pub fn new(num_vars: usize, clauses: Vec<Vec<Literal>>) -> Self {
        let mut solver = Solver {
            num_vars,
            trail: Trail::new(num_vars),
            clause_db: ClauseDB::new(num_vars),
            activity: vec![0.0; num_vars],
            var_inc: 1.0,
            order: (1..=num_vars as u32).map(Variable::new).collect(),
            stats: Stats::default(),
            restart_threshold: 100,
            conflicts_since_restart: 0,
            contradicted: false,
        };

        // Add all clauses to the database.
        // Unit clauses are enqueued for immediate propagation.
        // Empty clauses mean immediate UNSAT (handled by solve()).
        for lits in clauses {
            if lits.is_empty() {
                // Empty clause → unsatisfiable. We add it anyway;
                // solve() will detect this.
                solver.clause_db.add_clause(Clause::new(lits, false));
            } else if lits.len() == 1 {
                // Unit clause → immediately assign at level 0.
                let lit = lits[0];
                if solver.trail.literal_value(lit) == LiftedBool::Undefined {
                    let cref = solver.clause_db.add_clause(Clause::new(lits, false));
                    solver.trail.assign(lit, Reason::Propagated(cref));
                } else if solver.trail.literal_value(lit) == LiftedBool::False {
                    // Conflicting unit clause — UNSAT.
                    solver.clause_db.add_clause(Clause::new(lits, false));
                    solver.contradicted = true;
                }
                // If already true, skip (redundant).
            } else {
                solver.clause_db.add_clause(Clause::new(lits, false));
            }
        }

        solver
    }

    /// Solve the SAT instance. Returns SAT with a model or UNSAT.
    pub fn solve(&mut self) -> SolveResult {
        // Check for contradictions found during initialization.
        if self.contradicted {
            return SolveResult::Unsatisfiable;
        }

        // Check for empty clauses (immediate UNSAT).
        for i in 0..self.clause_db.num_clauses() {
            if self.clause_db.clause(ClauseRef(i as u32)).is_empty() {
                return SolveResult::Unsatisfiable;
            }
        }

        // Initial propagation of unit clauses at level 0.
        if self.propagate().is_some() {
            return SolveResult::Unsatisfiable;
        }

        // Main CDCL loop.
        loop {
            // Are all variables assigned? If so, we have a satisfying assignment.
            if self.trail.num_assigned() == self.num_vars {
                return self.build_model();
            }

            // Check restart.
            if self.should_restart() {
                self.restart();
            }

            // Make a decision: pick an unassigned variable and assign it.
            self.decide();

            // Propagate and resolve any conflicts.
            loop {
                match self.propagate() {
                    None => break, // No conflict, continue to next decision.
                    Some(conflict_clause) => {
                        self.stats.conflicts += 1;
                        self.conflicts_since_restart += 1;

                        // Conflict at decision level 0 means UNSAT — there are
                        // no decisions to undo, so the formula is unsatisfiable.
                        if self.trail.decision_level() == 0 {
                            return SolveResult::Unsatisfiable;
                        }

                        // Analyze the conflict: find a learned clause and
                        // the decision level to backtrack to.
                        let (learned_clause, backtrack_level) =
                            self.analyze_conflict(conflict_clause);

                        // Backtrack to the computed level.
                        self.trail.backtrack_to(backtrack_level);

                        // Add the learned clause and let it propagate.
                        // The learned clause is constructed so that after
                        // backtracking, it becomes unit — its first literal
                        // is the only unassigned one, so it's immediately
                        // forced to be true.
                        let asserting_lit = learned_clause[0];
                        let cref = self.clause_db.add_clause(Clause::new(
                            learned_clause,
                            true,
                        ));
                        self.stats.learned_clauses += 1;

                        self.trail
                            .assign(asserting_lit, Reason::Propagated(cref));

                        // Decay variable activities.
                        self.decay_activities();

                        // Continue propagating (the new assignment may cause
                        // another conflict or more propagations).
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Boolean Constraint Propagation (BCP)
    // -----------------------------------------------------------------------

    /// Propagate all pending assignments using the two-watched-literal scheme.
    ///
    /// Returns `None` if no conflict, or `Some(clause_ref)` identifying the
    /// clause that became falsified (the conflict clause).
    ///
    /// This is the inner loop of the solver — it runs millions of times, so
    /// every operation is carefully optimized. The 2WL scheme ensures we only
    /// look at clauses when one of their watched literals becomes false.
    fn propagate(&mut self) -> Option<ClauseRef> {
        while let Some(lit) = self.trail.next_to_propagate() {
            self.stats.propagations += 1;

            // `lit` just became true, so `¬lit` just became false.
            // We need to check all clauses watching `¬lit`.
            let false_lit = !lit;

            // Take the watch list so we can iterate and modify it.
            let mut watches = self.clause_db.take_watches(false_lit);
            let mut i = 0;
            let mut conflict = None;

            while i < watches.len() {
                let watch = watches[i];

                // Quick check: is the other watched literal already satisfied?
                // If so, the clause is satisfied regardless — skip it.
                if self.trail.literal_value(watch.other) == LiftedBool::True {
                    i += 1;
                    continue;
                }

                // We need to examine the full clause.
                // Make sure `false_lit` is at position 1 in the clause,
                // and `other` is at position 0. This is a convention that
                // simplifies the code: lits[0] is always the "other" watched
                // literal, and lits[1] is the one that just became false.
                //
                // We find `false_lit` in the clause and swap it to position 1.
                let clause_lits = self.clause_db.clause_mut(watch.clause);
                if clause_lits.lits[0] == false_lit {
                    clause_lits.lits.swap(0, 1);
                }

                let first = clause_lits.lits[0];

                // If the first literal is already true, clause is satisfied.
                if self.trail.literal_value(first) == LiftedBool::True {
                    // Update the cached other literal in the watch.
                    watches[i].other = first;
                    i += 1;
                    continue;
                }

                // Try to find a new literal to watch (a non-false literal
                // at position >= 2).
                let mut found_new_watch = false;
                let clause_lits = self.clause_db.clause_mut(watch.clause);
                for j in 2..clause_lits.lits.len() {
                    if self.trail.literal_value(clause_lits.lits[j]) != LiftedBool::False
                    {
                        // Found one! Swap it to position 1 and update watches.
                        clause_lits.lits.swap(1, j);
                        let new_watch_lit = clause_lits.lits[1];

                        // Add a new watch for this literal.
                        self.clause_db.watches_mut(new_watch_lit).push(Watch {
                            clause: watch.clause,
                            other: first,
                        });

                        // Remove the current watch by swapping with the last.
                        watches.swap_remove(i);
                        // Don't increment i — the swapped element needs processing.
                        found_new_watch = true;
                        break;
                    }
                }

                if found_new_watch {
                    continue;
                }

                // No new watch found. All literals except `first` are false.
                // Update the cached other literal.
                watches[i].other = first;

                if self.trail.literal_value(first) == LiftedBool::False {
                    // All literals are false → CONFLICT.
                    // Restore remaining watches and return the conflict.
                    conflict = Some(watch.clause);
                    break;
                } else {
                    // first is Undefined, all others false → UNIT PROPAGATION.
                    // first must be true.
                    self.trail.assign(first, Reason::Propagated(watch.clause));
                    i += 1;
                }
            }

            // Restore the watch list (may have been modified).
            self.clause_db.restore_watches(false_lit, watches);

            if conflict.is_some() {
                return conflict;
            }
        }

        None
    }

    // -----------------------------------------------------------------------
    // Conflict Analysis
    // -----------------------------------------------------------------------

    /// Analyze a conflict and produce a learned clause.
    ///
    /// This is the heart of CDCL. When propagation finds a conflict (a clause
    /// with all literals false), we trace back through the implication graph
    /// to find the "first Unique Implication Point" (1UIP) — the most recent
    /// decision or propagation that, if reversed, would prevent this conflict.
    ///
    /// The algorithm:
    /// 1. Start with the conflict clause
    /// 2. Count how many of its literals were assigned at the current decision level
    /// 3. While more than one literal is from the current level:
    ///    a. Pick the most recent such literal on the trail
    ///    b. Replace it with its reason clause (resolution)
    ///    c. Update the count
    /// 4. The result is a clause with exactly one literal from the current level
    ///    (the 1UIP literal) — this is the asserting literal.
    ///
    /// Returns: (learned_clause, backtrack_level)
    /// The learned clause has the asserting literal at position 0 and the
    /// literal with the highest decision level at position 1 (for watch setup).
    fn analyze_conflict(&mut self, conflict: ClauseRef) -> (Vec<Literal>, u32) {
        let current_level = self.trail.decision_level();
        let mut learned: Vec<Literal> = Vec::new();
        let mut seen = vec![false; self.num_vars];
        let mut counter = 0; // Literals from current level still to resolve
        let mut trail_pos = self.trail.len() - 1;

        // Start resolution with the conflict clause.
        // All literals in the conflict clause are false under the current assignment.
        let conflict_lits: Vec<Literal> =
            self.clause_db.clause(conflict).lits.clone();
        for &lit in &conflict_lits {
            let var = lit.variable();
            if !seen[var.index()] {
                seen[var.index()] = true;
                self.bump_activity(var);
                if self.trail.level_of(var) == current_level {
                    counter += 1;
                } else if self.trail.level_of(var) > 0 {
                    // Literal from a lower level → include in learned clause.
                    // The literal is false now and stays false after backtracking.
                    learned.push(lit);
                }
                // Level 0 literals are unconditionally forced, so skip them.
            }
        }

        // Resolve backwards through the trail until we reach the 1UIP.
        let asserting_lit = loop {
            // Find the most recent seen literal on the trail.
            while trail_pos > 0
                && !seen[self.trail.entry_at(trail_pos).literal.variable().index()]
            {
                trail_pos -= 1;
            }

            let entry = *self.trail.entry_at(trail_pos);
            let var = entry.literal.variable();
            seen[var.index()] = false;
            counter -= 1;

            if counter == 0 {
                // This is the 1UIP — the asserting literal.
                // entry.literal is on the trail (true), so !entry.literal is
                // false. After backtracking, it becomes undefined and gets
                // propagated to true by the learned clause.
                break !entry.literal;
            }

            // Resolve with this literal's reason clause.
            // Skip the propagated literal at index 0 — it's the variable
            // we're currently resolving away.
            if let Reason::Propagated(reason_clause) = entry.reason {
                let reason_lits: Vec<Literal> =
                    self.clause_db.clause(reason_clause).lits.clone();
                for &lit in &reason_lits[1..] {
                    let v = lit.variable();
                    if !seen[v.index()] {
                        seen[v.index()] = true;
                        self.bump_activity(v);
                        if self.trail.level_of(v) == current_level {
                            counter += 1;
                        } else if self.trail.level_of(v) > 0 {
                            learned.push(lit);
                        }
                    }
                }
            }

            if trail_pos == 0 {
                break !entry.literal;
            }
            trail_pos -= 1;
        };

        // Put the asserting literal at position 0.
        learned.insert(0, asserting_lit);

        // Find the backtrack level: the highest decision level among the
        // non-asserting literals in the learned clause. If there are no
        // other literals (unit learned clause), backtrack to level 0.
        let backtrack_level = if learned.len() == 1 {
            0
        } else {
            let mut max_level = 0u32;
            let mut max_idx = 1;
            for i in 1..learned.len() {
                let lvl = self.trail.level_of(learned[i].variable());
                if lvl > max_level {
                    max_level = lvl;
                    max_idx = i;
                }
            }
            // Put the literal with the highest level at position 1
            // so the watches are set up correctly.
            learned.swap(1, max_idx);
            max_level
        };

        (learned, backtrack_level)
    }

    // -----------------------------------------------------------------------
    // Decision (VSIDS)
    // -----------------------------------------------------------------------

    /// Pick an unassigned variable and create a new decision level.
    ///
    /// We use the VSIDS (Variable State Independent Decaying Sum) heuristic:
    /// pick the unassigned variable with the highest activity score. Variables
    /// involved in recent conflicts get bumped, so the solver focuses on the
    /// "hot" part of the search space.
    fn decide(&mut self) {
        self.stats.decisions += 1;

        // Find the unassigned variable with the highest activity.
        // In a production solver, this would use a priority queue (heap).
        // We sort the order array for clarity.
        self.order
            .sort_by(|a, b| self.activity[b.index()].partial_cmp(&self.activity[a.index()]).unwrap());

        let var = self
            .order
            .iter()
            .find(|&&v| !self.trail.is_assigned(v))
            .copied()
            .expect("decide() called with all variables assigned");

        // Start a new decision level and assign the variable.
        // We default to trying the positive literal first.
        self.trail.new_decision_level();
        self.trail.assign(var.positive(), Reason::Decision);
    }

    /// Bump the activity of a variable (called during conflict analysis).
    fn bump_activity(&mut self, var: Variable) {
        self.activity[var.index()] += self.var_inc;

        // If activities get too large, rescale to prevent overflow.
        if self.activity[var.index()] > 1e100 {
            for a in self.activity.iter_mut() {
                *a *= 1e-100;
            }
            self.var_inc *= 1e-100;
        }
    }

    /// Decay all variable activities by increasing the increment.
    /// This effectively makes older activity bumps worth less.
    fn decay_activities(&mut self) {
        self.var_inc *= 1.0 / 0.95; // Decay factor of 0.95
    }

    // -----------------------------------------------------------------------
    // Restarts
    // -----------------------------------------------------------------------

    /// Whether the solver should restart.
    ///
    /// We use the Luby sequence for restart intervals. The Luby sequence is:
    /// 1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8, ...
    ///
    /// This has been shown to be theoretically optimal for randomized algorithms
    /// where the runtime distribution is unknown.
    fn should_restart(&self) -> bool {
        self.conflicts_since_restart >= self.restart_threshold
    }

    /// Perform a restart: backtrack to level 0 but keep learned clauses.
    ///
    /// This is the key insight: learned clauses persist across restarts,
    /// so each restart benefits from everything learned so far.
    fn restart(&mut self) {
        if self.trail.decision_level() > 0 {
            self.trail.backtrack_to(0);
        }
        self.stats.restarts += 1;
        self.conflicts_since_restart = 0;

        // Luby-like restart: double the threshold each time.
        // (A real solver would use the proper Luby sequence.)
        self.restart_threshold = (self.restart_threshold as f64 * 1.5) as u64;
    }

    // -----------------------------------------------------------------------
    // Model extraction
    // -----------------------------------------------------------------------

    /// Build the satisfying assignment from the current trail.
    fn build_model(&self) -> SolveResult {
        let mut assignment = vec![false; self.num_vars];
        for i in 0..self.num_vars {
            let var = Variable::new(i as u32 + 1);
            assignment[i] = self.trail.value(var) == LiftedBool::True;
        }
        SolveResult::Satisfiable(assignment)
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: create literals from DIMACS integers.
    fn lits(dimacs: &[i32]) -> Vec<Literal> {
        dimacs.iter().map(|&d| Literal::from_dimacs(d)).collect()
    }

    #[test]
    fn solve_simple_sat() {
        // (x1 ∨ x2) ∧ (¬x1 ∨ x2) ∧ (x1 ∨ ¬x2)
        // Solution: x1=T, x2=T
        let clauses = vec![lits(&[1, 2]), lits(&[-1, 2]), lits(&[1, -2])];
        let mut solver = Solver::new(2, clauses);
        let result = solver.solve();
        match result {
            SolveResult::Satisfiable(model) => {
                // Verify: at least one of x1, x2 is true in each clause
                assert!(model[0] || model[1]); // x1 ∨ x2
                assert!(!model[0] || model[1]); // ¬x1 ∨ x2
                assert!(model[0] || !model[1]); // x1 ∨ ¬x2
            }
            SolveResult::Unsatisfiable => panic!("Expected SAT"),
        }
    }

    #[test]
    fn solve_simple_unsat() {
        // (x1) ∧ (¬x1) — clearly unsatisfiable
        let clauses = vec![lits(&[1]), lits(&[-1])];
        let mut solver = Solver::new(1, clauses);
        match solver.solve() {
            SolveResult::Unsatisfiable => {} // correct
            SolveResult::Satisfiable(_) => panic!("Expected UNSAT"),
        }
    }

    #[test]
    fn solve_empty_formula() {
        // No clauses → trivially satisfiable
        let clauses: Vec<Vec<Literal>> = vec![];
        let mut solver = Solver::new(3, clauses);
        match solver.solve() {
            SolveResult::Satisfiable(_) => {} // correct
            SolveResult::Unsatisfiable => panic!("Expected SAT"),
        }
    }

    #[test]
    fn solve_empty_clause() {
        // Contains an empty clause → trivially unsatisfiable
        let clauses = vec![vec![], lits(&[1, 2])];
        let mut solver = Solver::new(2, clauses);
        match solver.solve() {
            SolveResult::Unsatisfiable => {} // correct
            SolveResult::Satisfiable(_) => panic!("Expected UNSAT"),
        }
    }

    #[test]
    fn solve_all_units() {
        // (x1) ∧ (x2) ∧ (¬x3) — all unit clauses
        let clauses = vec![lits(&[1]), lits(&[2]), lits(&[-3])];
        let mut solver = Solver::new(3, clauses);
        match solver.solve() {
            SolveResult::Satisfiable(model) => {
                assert!(model[0]); // x1 = true
                assert!(model[1]); // x2 = true
                assert!(!model[2]); // x3 = false
            }
            SolveResult::Unsatisfiable => panic!("Expected SAT"),
        }
    }

    #[test]
    fn solve_needs_backtracking() {
        // A formula that requires backtracking:
        // (x1 ∨ x2) ∧ (x1 ∨ ¬x2) ∧ (¬x1 ∨ x3) ∧ (¬x1 ∨ ¬x3) ∧ (x2 ∨ x3)
        //
        // If solver decides x1=F, then clause 1 forces x2=T, clause 2 forces x2=F → conflict.
        // If solver decides x1=T, then clause 3 forces x3=T, clause 4 forces x3=F → conflict.
        // Wait — is this UNSAT? Let's check:
        // x1=T: clauses 1,2 satisfied. Clause 3: x3 must be T. Clause 4: x3 must be F. Conflict.
        // x1=F: clause 1: x2=T. Clause 2: x2 must be F. Conflict.
        // Yes, this is UNSAT.
        let clauses = vec![
            lits(&[1, 2]),
            lits(&[1, -2]),
            lits(&[-1, 3]),
            lits(&[-1, -3]),
        ];
        let mut solver = Solver::new(3, clauses);
        match solver.solve() {
            SolveResult::Unsatisfiable => {} // correct
            SolveResult::Satisfiable(_) => panic!("Expected UNSAT"),
        }
    }

    #[test]
    fn solve_3sat_instance() {
        // A satisfiable random 3-SAT instance with 5 vars.
        // (1 2 3)(1 -2 4)(-1 3 5)(-2 -3 4)(1 4 5)(-3 -4 5)(2 3 -5)
        let clauses = vec![
            lits(&[1, 2, 3]),
            lits(&[1, -2, 4]),
            lits(&[-1, 3, 5]),
            lits(&[-2, -3, 4]),
            lits(&[1, 4, 5]),
            lits(&[-3, -4, 5]),
            lits(&[2, 3, -5]),
        ];
        let mut solver = Solver::new(5, clauses);
        match solver.solve() {
            SolveResult::Satisfiable(model) => {
                // Verify model satisfies all clauses.
                let val = |d: i32| -> bool {
                    let v = d.unsigned_abs() as usize - 1;
                    if d > 0 { model[v] } else { !model[v] }
                };
                assert!(val(1) || val(2) || val(3));
                assert!(val(1) || val(-2) || val(4));
                assert!(val(-1) || val(3) || val(5));
                assert!(val(-2) || val(-3) || val(4));
                assert!(val(1) || val(4) || val(5));
                assert!(val(-3) || val(-4) || val(5));
                assert!(val(2) || val(3) || val(-5));
            }
            SolveResult::Unsatisfiable => panic!("Expected SAT"),
        }
    }

    #[test]
    fn solve_pigeonhole_2_1() {
        // 2 pigeons, 1 hole: each pigeon must be in the hole,
        // but the hole can only hold 1 pigeon. UNSAT.
        //
        // Variables: p11 (pigeon 1 in hole 1), p21 (pigeon 2 in hole 1)
        // Clauses: (p11) ∧ (p21) ∧ (¬p11 ∨ ¬p21)
        let clauses = vec![lits(&[1]), lits(&[2]), lits(&[-1, -2])];
        let mut solver = Solver::new(2, clauses);
        match solver.solve() {
            SolveResult::Unsatisfiable => {} // correct
            SolveResult::Satisfiable(_) => panic!("Expected UNSAT"),
        }
    }
}
