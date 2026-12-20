# Goals

Development is driven by **goals**: a precise Lean statement first, then a tree of sub-goals, and only work
that closes a node of some tree. Goals live in `lean/TDLean/Goals/`, one file per goal.

Convention: a node is `def <Name> : Prop`; it is **closed** by `theorem <Name>.proof`, or reduced to a child
by `theorem <Name>.of_<child>`. Every closed node carries a `#guard_msgs` axiom guard (no `Classical.choice`).
`python3 lean/scripts/goals_status.py` prints every tree and its open leaves.

| Goal | File | Headline | Status |
|---|---|---|---|
| Constructive PNT with explicit error | `Goals/PNT.lean` | `\|π(N) − Li(N)\| ≤ C·N·log²N / 2^s` for `(A+1)s² ≤ log₂ N` | **closed** (`Statement.proof`, axioms `[propext, Quot.sound]`, Mathlib-free closure of 518 modules); constants explicit but astronomically large |
| Dirichlet's theorem with a count | `Goals/Dirichlet.lean` | `Σ_{p ≤ N, p ≡ a (q)} log p/p ≥ log N/q − C` for `gcd(a,q) = 1` | **open**; `MertensFirst` **closed** (`Cx.mertens1`: `\|Σ_{p≤N} log p/p − log N\| ≤ 4`, `[propext, Quot.sound]`); `Statement4` **closed** (q = 4, `C = 5`, `Cx.d4dirichlet`: elementary, `2/3 ≤ Σ_{m≤M} χ₄(m)/m ≤ 1` replaces `L(1,χ₄) ≠ 0`, `[propext, Quot.sound]`); next to state: `CharGroup q`, `LOneApart q`, `MertensChi` |

Choosing a goal: a known theorem with a precise statement (so progress is measurable), not an open
conjecture; open problems are stated, not targeted, in `Constructive/CxOpen.lean`.
