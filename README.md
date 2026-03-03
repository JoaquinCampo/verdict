# Verdict

A CDCL SAT solver written to be read.

Verdict is a from-scratch implementation of a modern SAT solver in Rust. It exists not to compete with industrial solvers, but to make the ideas behind them genuinely understandable. Every module is documented, every design choice is explained, and the code is structured to teach.

## What is SAT?

The **Boolean satisfiability problem** (SAT) asks: given a formula made of Boolean variables combined with AND, OR, and NOT, is there some assignment of true/false to the variables that makes the whole formula true?

For example:

```
(x₁ ∨ ¬x₂ ∨ x₃) ∧ (¬x₁ ∨ x₂) ∧ (x₂ ∨ ¬x₃)
```

Setting x₁ = true, x₂ = true, x₃ = true satisfies all three clauses. So this formula is **satisfiable**.

SAT was the first problem proven NP-complete (Cook-Levin theorem, 1971). This means every problem in NP — scheduling, graph coloring, circuit design, cryptographic attacks — can be translated into a SAT instance. If you could solve SAT efficiently, you could solve all of them.

In practice, modern SAT solvers *are* used to solve real-world instances with millions of variables. They power:

- **Hardware verification** — proving that a chip design meets its specification
- **Software analysis** — finding bugs by encoding program paths as formulas
- **Planning & scheduling** — encoding constraints and finding valid plans
- **Package managers** — resolving dependency constraints (e.g., apt, cargo)
- **Cryptanalysis** — breaking ciphers by encoding them as satisfiability problems

The formulas are written in **Conjunctive Normal Form** (CNF): a conjunction (AND) of clauses, where each clause is a disjunction (OR) of literals, and each literal is a variable or its negation. Any Boolean formula can be converted to CNF.

## How CDCL works

### The foundation: DPLL

The Davis-Putnam-Logemann-Loveland (DPLL) algorithm (1962) is the starting point. It combines three ideas:

**Unit propagation.** If a clause has only one unassigned literal (all others are false), that literal *must* be true for the clause to be satisfied. This forced assignment is called a *unit implication*, and it often cascades: making one literal true can create new unit clauses, which force more assignments.

**Decisions.** When no more propagations are possible, pick an unassigned variable and guess its value. This is a *decision*, and it opens a new *decision level* — a checkpoint we can return to.

**Backtracking.** If all literals in some clause become false, we have a *conflict*. Undo the most recent decision, try the opposite value. If both values lead to conflicts, backtrack further.

DPLL is correct and complete, but it's slow. It backtracks one level at a time (chronological backtracking), and it keeps making the same mistakes because it doesn't learn from conflicts.

### What CDCL adds

Conflict-Driven Clause Learning (CDCL) transforms DPLL from a brute-force search into something remarkably more intelligent.

**Conflict analysis.** When a conflict occurs, don't just backtrack — analyze *why* it happened. The solver maintains an **implication graph**: each propagated literal points back to the clause that forced it. By tracing backward from the conflict, we find a small set of assignments that inevitably cause this conflict. This set becomes a new **learned clause** — added to the formula to prevent the solver from ever reaching this same dead end again.

**Non-chronological backtracking.** The learned clause tells us exactly how far back we need to jump. If the conflict was caused by decisions at levels 2 and 7, there's no point trying level 6, 5, 4, or 3 — none of them matter. We jump directly to level 2. This is called *backjumping*, and it can skip enormous portions of the search space.

**Two-watched literals.** The naive approach to unit propagation scans every clause on every assignment — far too slow. The two-watched-literal scheme (from Chaff, 2001) watches exactly two literals per clause. We only examine a clause when one of its watched literals becomes false. The key insight: when we backtrack, the watches are still valid, so there's nothing to undo. This makes backtracking essentially free.

**VSIDS decision heuristic.** Which variable should we decide on next? VSIDS (Variable State Independent Decaying Sum) keeps a score for each variable, bumped whenever the variable appears in a conflict. Scores decay over time, so the solver focuses on variables involved in *recent* conflicts. This is surprisingly effective — it guides the solver toward the "active" part of the formula.

**Restarts.** Periodically, the solver restarts from scratch (keeping all learned clauses). This sounds wasteful, but it prevents the solver from getting stuck in unproductive regions of the search space. With learned clauses retained, the restart doesn't lose progress — it gets a fresh chance to make better decisions.

## Usage

```bash
cargo run --release -- examples/simple_sat.cnf
```

### DIMACS CNF format

Verdict reads formulas in the standard DIMACS CNF format used by the SAT competition:

```
c This is a comment
c Variables are numbered 1, 2, 3, ...
c Negative means negation: -1 means NOT x1
p cnf 3 2
1 -2 3 0
-1 2 0
```

- Lines starting with `c` are comments
- The `p cnf <variables> <clauses>` line declares the problem size
- Each subsequent line is a clause: a space-separated list of literals, terminated by `0`
- Positive integer `n` means variable xₙ; negative `-n` means ¬xₙ

## Building

```bash
cargo build --release    # optimized build
cargo test               # run the test suite
```

## Example walkthrough

Let's trace through how Verdict solves `examples/simple_sat.cnf`:

```
Formula: (x₁ ∨ x₂) ∧ (¬x₁ ∨ x₃) ∧ (¬x₂ ∨ ¬x₃)
```

**Step 1 — Decision.** No unit clauses, so we decide: x₁ = true (level 1).

**Step 2 — Propagation.** Clause 2 is (¬x₁ ∨ x₃). Since x₁ is true, ¬x₁ is false, so x₃ must be true. Propagate: x₃ = true.

**Step 3 — Propagation.** Clause 3 is (¬x₂ ∨ ¬x₃). Since x₃ is true, ¬x₃ is false, so ¬x₂ must be true. Propagate: x₂ = false.

**Step 4 — Check.** All variables assigned: x₁ = true, x₂ = false, x₃ = true. Verify:
- Clause 1: (T ∨ F) = T
- Clause 2: (F ∨ T) = T
- Clause 3: (T ∨ F) = T

All satisfied. **Result: SATISFIABLE.**

No conflicts occurred in this small example. For a conflict-driven example, try `examples/pigeonhole_3_2.cnf` — the solver will discover through repeated conflicts that 3 pigeons cannot fit into 2 holes.

## Project structure

```
src/
  types.rs      Core types: Variable, Literal, Clause, LiftedBool.
                Variables are 1-indexed (DIMACS convention). Literals use
                a compact 2n+sign encoding for efficient array indexing.

  trail.rs      The assignment trail — a chronological record of decisions
                and propagations, organized by decision level. Supports
                non-chronological backtracking by jumping to any level.

  clause_db.rs  Clause storage with the two-watched-literal scheme.
                Watch lists are indexed by literal, so when a literal
                becomes false, we find affected clauses in O(1).

  solver.rs     The CDCL solver loop: propagation (BCP), conflict analysis
                (1UIP), VSIDS branching, and restart scheduling.

  parser.rs     DIMACS CNF file parser.

  main.rs       Entry point: parse input, solve, print result.
```

## References

The ideas in Verdict come from decades of SAT research. The key papers:

- **GRASP** — Marques-Silva & Sakallah, "GRASP: A Search Algorithm for Propositional Satisfiability" (1999). Introduced conflict-driven clause learning and non-chronological backtracking.
- **Chaff** — Moskewicz et al., "Chaff: Engineering an Efficient SAT Solver" (2001). Introduced the two-watched-literal scheme and VSIDS heuristic.
- **MiniSat** — Een & Sorensson, "An Extensible SAT-solver" (2003). A clean, minimal CDCL implementation that influenced virtually every modern solver.

For a comprehensive treatment, see the *Handbook of Satisfiability* (Biere et al., 2009).

## License

MIT
