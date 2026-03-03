//! The clause database — storage and indexing for all clauses.
//!
//! # The Two-Watched-Literal Scheme
//!
//! The key insight that makes modern SAT solvers fast is the **two-watched-literal**
//! (2WL) scheme, introduced in the Chaff solver (2001).
//!
//! The naive approach to unit propagation is: for each assignment, scan every
//! clause to see if it's become unit or conflicting. This is O(clauses × literals)
//! per assignment — far too slow.
//!
//! The 2WL trick: for each clause, we "watch" exactly two of its unassigned or
//! satisfied literals. We only need to look at a clause when one of its watched
//! literals becomes false. At that point, we try to find a new literal to watch:
//!
//! - If we find an unassigned or satisfied literal → swap it in, clause is fine
//! - If the other watched literal is satisfied → clause is satisfied, ignore
//! - If the other watched literal is unassigned → clause is unit, propagate!
//! - If the other watched literal is also false → conflict!
//!
//! The beautiful property: when we backtrack, we don't need to update the watch
//! lists at all. Watches only move "forward" (to non-false literals), so after
//! backtracking, the watched literals are still valid — they may not be optimal,
//! but they're never wrong.

use crate::types::{Clause, ClauseRef, Literal};

// ---------------------------------------------------------------------------
// Watch — an entry in a literal's watch list
// ---------------------------------------------------------------------------

/// An entry in a watch list: "this clause is watching this literal."
///
/// We also cache the other watched literal as a performance optimization.
/// When checking whether to scan a clause, we can first check if the other
/// watched literal is already satisfied — if so, the clause is satisfied
/// and we can skip it entirely, without even loading the clause from memory.
#[derive(Clone, Copy, Debug)]
pub struct Watch {
    /// The clause that's watching.
    pub clause: ClauseRef,
    /// The other literal being watched in this clause (cached for speed).
    pub other: Literal,
}

// ---------------------------------------------------------------------------
// ClauseDB
// ---------------------------------------------------------------------------

/// The clause database: stores clauses and maintains watch lists.
pub struct ClauseDB {
    /// All clauses, indexed by ClauseRef.
    clauses: Vec<Clause>,

    /// Watch lists: for each literal, the list of clauses watching it.
    /// Indexed by `literal.index()`.
    ///
    /// When literal `l` is set to false (i.e., `¬l` is set to true),
    /// we scan `watches[l.index()]` to find clauses that need attention.
    watches: Vec<Vec<Watch>>,
}

impl ClauseDB {
    /// Create a new clause database for a problem with `num_vars` variables.
    pub fn new(num_vars: usize) -> Self {
        ClauseDB {
            clauses: Vec::new(),
            // 2 literal indices per variable (positive and negative)
            watches: vec![Vec::new(); num_vars * 2],
        }
    }

    /// Add a clause to the database and set up its watches.
    ///
    /// The clause must have at least 2 literals. Unit and empty clauses
    /// are handled separately by the solver (they're immediately propagated
    /// or cause an immediate UNSAT).
    ///
    /// Returns the clause reference for the newly added clause.
    pub fn add_clause(&mut self, clause: Clause) -> ClauseRef {
        let cref = ClauseRef(self.clauses.len() as u32);

        if clause.len() >= 2 {
            // Watch the first two literals.
            let lit0 = clause.lits[0];
            let lit1 = clause.lits[1];

            self.watches[lit0.index()].push(Watch {
                clause: cref,
                other: lit1,
            });
            self.watches[lit1.index()].push(Watch {
                clause: cref,
                other: lit0,
            });
        }

        self.clauses.push(clause);
        cref
    }

    /// Get a reference to a clause by its handle.
    pub fn clause(&self, cref: ClauseRef) -> &Clause {
        &self.clauses[cref.index()]
    }

    /// Get a mutable reference to a clause by its handle.
    pub fn clause_mut(&mut self, cref: ClauseRef) -> &mut Clause {
        &mut self.clauses[cref.index()]
    }

    /// Get the watch list for a literal (clauses watching it).
    pub fn watches(&self, lit: Literal) -> &[Watch] {
        &self.watches[lit.index()]
    }

    /// Get the mutable watch list for a literal.
    pub fn watches_mut(&mut self, lit: Literal) -> &mut Vec<Watch> {
        &mut self.watches[lit.index()]
    }

    /// Take the watch list for a literal, leaving an empty vec in place.
    /// This is used during propagation to iterate over watches while modifying them.
    pub fn take_watches(&mut self, lit: Literal) -> Vec<Watch> {
        std::mem::take(&mut self.watches[lit.index()])
    }

    /// Put a watch list back for a literal.
    pub fn restore_watches(&mut self, lit: Literal, watches: Vec<Watch>) {
        self.watches[lit.index()] = watches;
    }

    /// Number of clauses in the database.
    pub fn num_clauses(&self) -> usize {
        self.clauses.len()
    }

    /// Number of learned clauses.
    pub fn num_learned(&self) -> usize {
        self.clauses.iter().filter(|c| c.learned).count()
    }
}
