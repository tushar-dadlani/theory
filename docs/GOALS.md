# Goals

Development is driven by **goals**: a precise Lean statement first, then a tree of sub-goals, and only work
that closes a node of some tree. Goals live in `lean/TDLean/Goals/`, one file per goal.

Convention: a node is `def <Name> : Prop`; it is **closed** by `theorem <Name>.proof`, or reduced to a child
by `theorem <Name>.of_<child>`. Every closed node carries a `#guard_msgs` axiom guard (no `Classical.choice`).
`python3 lean/scripts/goals_status.py` prints every tree and its open leaves.

| Goal | File | Headline | Status |
|---|---|---|---|
| Constructive PNT with explicit error | `Goals/PNT.lean` | `\|π(N) − Li(N)\| ≤ C·N·log²N / 2^s` for `(A+1)s² ≤ log₂ N` | **closed** (`Statement.proof`, axioms `[propext, Quot.sound]`, Mathlib-free closure of 518 modules); constants explicit but astronomically large |

Choosing a goal: a known theorem with a precise statement (so progress is measurable), not an open
conjecture; open problems are stated, not targeted, in `Constructive/CxOpen.lean`.
