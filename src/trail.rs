//! The assignment trail — the solver's memory of what it knows.
//!
//! As the solver runs, it makes **decisions** (guesses) and **propagations**
//! (forced assignments). These are recorded on the trail in chronological order,
//! organized into **decision levels**.
//!
//! Decision level 0 is special: it contains assignments that are unconditionally
//! true (like unit clauses from the input). Every decision starts a new level,
//! and all propagations caused by that decision belong to the same level.
//!
//! When a conflict occurs, the solver backtracks by undoing assignments from
//! the trail — potentially jumping back multiple decision levels at once
//! (non-chronological backtracking).
//!
//! ```text
//! Level 0:  x₁=T (unit)   x₅=F (unit)
//! Level 1:  x₂=T (decide) → x₃=F (propagate) → x₇=T (propagate)
//! Level 2:  x₄=F (decide) → x₆=T (propagate)
//!           ↑ decision      ↑ these were forced by the decision + clauses
//! ```

use crate::types::{ClauseRef, LiftedBool, Literal, Variable};

// ---------------------------------------------------------------------------
// TrailEntry — one assignment on the trail
// ---------------------------------------------------------------------------

/// Why a literal was assigned.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// A decision (guess) — the solver chose this assignment.
    Decision,
    /// Forced by unit propagation from a specific clause.
    /// The clause reference lets us reconstruct the implication graph
    /// during conflict analysis.
    Propagated(ClauseRef),
}

/// A single assignment recorded on the trail.
#[derive(Clone, Copy, Debug)]
pub struct TrailEntry {
    /// The literal that was set to true.
    pub literal: Literal,
    /// The decision level at which this assignment was made.
    pub level: u32,
    /// Why this assignment was made.
    pub reason: Reason,
}

// ---------------------------------------------------------------------------
// Trail
// ---------------------------------------------------------------------------

/// The assignment trail — a chronological record of all current assignments.
pub struct Trail {
    /// The assignments, in chronological order.
    entries: Vec<TrailEntry>,

    /// Current value of each variable: True, False, or Undefined.
    /// Indexed by `variable.index()`.
    values: Vec<LiftedBool>,

    /// The decision level at which each variable was assigned.
    /// Indexed by `variable.index()`.
    levels: Vec<u32>,

    /// The reason each variable was assigned.
    /// Indexed by `variable.index()`.
    reasons: Vec<Option<Reason>>,

    /// The position in `entries` where each decision level starts.
    /// `level_starts[k]` is the index in `entries` of the first assignment
    /// at decision level `k`. This enables efficient backtracking.
    level_starts: Vec<usize>,

    /// The current decision level.
    current_level: u32,

    /// Index into `entries` of the next literal to propagate.
    /// BCP processes literals from `propagation_head` to `entries.len()`.
    propagation_head: usize,
}

impl Trail {
    /// Create a new trail for a problem with `num_vars` variables.
    pub fn new(num_vars: usize) -> Self {
        Trail {
            entries: Vec::with_capacity(num_vars),
            values: vec![LiftedBool::Undefined; num_vars],
            levels: vec![0; num_vars],
            reasons: vec![None; num_vars],
            level_starts: vec![0], // level 0 starts at index 0
            current_level: 0,
            propagation_head: 0,
        }
    }

    /// The current decision level.
    pub fn decision_level(&self) -> u32 {
        self.current_level
    }

    /// Start a new decision level. Called before making a decision.
    pub fn new_decision_level(&mut self) {
        self.current_level += 1;
        self.level_starts.push(self.entries.len());
    }

    /// Assign a literal (set it to true) at the current decision level.
    ///
    /// For a positive literal x, this sets x = True.
    /// For a negative literal ¬x, this sets x = False (making ¬x true).
    pub fn assign(&mut self, literal: Literal, reason: Reason) {
        let var = literal.variable();
        let value = if literal.is_positive() {
            LiftedBool::True
        } else {
            LiftedBool::False
        };

        debug_assert_eq!(
            self.values[var.index()],
            LiftedBool::Undefined,
            "Assigning already-assigned variable {:?}",
            var
        );

        self.values[var.index()] = value;
        self.levels[var.index()] = self.current_level;
        self.reasons[var.index()] = Some(reason);

        self.entries.push(TrailEntry {
            literal,
            level: self.current_level,
            reason,
        });
    }

    /// Get the current value of a variable.
    pub fn value(&self, var: Variable) -> LiftedBool {
        self.values[var.index()]
    }

    /// Get the current value of a literal (considering polarity).
    pub fn literal_value(&self, lit: Literal) -> LiftedBool {
        self.values[lit.variable().index()].satisfies(lit)
    }

    /// Get the decision level at which a variable was assigned.
    pub fn level_of(&self, var: Variable) -> u32 {
        self.levels[var.index()]
    }

    /// Get the reason a variable was assigned.
    pub fn reason_of(&self, var: Variable) -> Option<Reason> {
        self.reasons[var.index()]
    }

    /// Whether a variable is currently assigned.
    pub fn is_assigned(&self, var: Variable) -> bool {
        self.values[var.index()] != LiftedBool::Undefined
    }

    /// The number of currently assigned variables.
    pub fn num_assigned(&self) -> usize {
        self.entries.len()
    }

    /// Get the next literal that needs propagation, advancing the head.
    /// Returns None if all assigned literals have been propagated.
    pub fn next_to_propagate(&mut self) -> Option<Literal> {
        if self.propagation_head < self.entries.len() {
            let lit = self.entries[self.propagation_head].literal;
            self.propagation_head += 1;
            Some(lit)
        } else {
            None
        }
    }

    /// Backtrack to the given decision level, undoing all assignments above it.
    ///
    /// This is the key operation for non-chronological backtracking: instead of
    /// undoing one level at a time, we can jump directly to the target level.
    pub fn backtrack_to(&mut self, target_level: u32) {
        debug_assert!(target_level < self.current_level);

        // Find where the target_level+1 starts — everything from there onward
        // needs to be undone.
        let restart_pos = self.level_starts[(target_level + 1) as usize];

        // Undo all assignments from restart_pos onward.
        for i in restart_pos..self.entries.len() {
            let var = self.entries[i].literal.variable();
            self.values[var.index()] = LiftedBool::Undefined;
            self.reasons[var.index()] = None;
        }

        // Truncate the trail and level markers.
        self.entries.truncate(restart_pos);
        self.level_starts.truncate((target_level + 1) as usize);
        self.current_level = target_level;

        // Reset propagation head — we may need to re-propagate.
        self.propagation_head = restart_pos;
    }

    /// All entries on the trail (for iteration during conflict analysis).
    pub fn entries(&self) -> &[TrailEntry] {
        &self.entries
    }

    /// Get the trail entry at a given position.
    pub fn entry_at(&self, pos: usize) -> &TrailEntry {
        &self.entries[pos]
    }

    /// Number of entries on the trail.
    pub fn len(&self) -> usize {
        self.entries.len()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn basic_assignment() {
        let mut trail = Trail::new(3);
        let v1 = Variable::new(1);
        let v2 = Variable::new(2);

        // Assign x1 = true at level 0
        trail.assign(v1.positive(), Reason::Decision);
        assert_eq!(trail.value(v1), LiftedBool::True);
        assert_eq!(trail.literal_value(v1.positive()), LiftedBool::True);
        assert_eq!(trail.literal_value(v1.negative()), LiftedBool::False);

        // Assign x2 = false at level 0
        trail.assign(v2.negative(), Reason::Decision);
        assert_eq!(trail.value(v2), LiftedBool::False);
    }

    #[test]
    fn backtracking() {
        let mut trail = Trail::new(3);
        let v1 = Variable::new(1);
        let v2 = Variable::new(2);
        let v3 = Variable::new(3);

        // Level 0: assign x1
        trail.assign(v1.positive(), Reason::Decision);

        // Level 1: decide x2
        trail.new_decision_level();
        trail.assign(v2.positive(), Reason::Decision);

        // Level 2: decide x3
        trail.new_decision_level();
        trail.assign(v3.negative(), Reason::Decision);

        assert_eq!(trail.decision_level(), 2);
        assert_eq!(trail.num_assigned(), 3);

        // Backtrack to level 0 (non-chronological)
        trail.backtrack_to(0);

        assert_eq!(trail.decision_level(), 0);
        assert_eq!(trail.num_assigned(), 1);
        assert!(trail.is_assigned(v1));
        assert!(!trail.is_assigned(v2));
        assert!(!trail.is_assigned(v3));
    }
}
