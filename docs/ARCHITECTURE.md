# Architecture

Status: **direction agreed, first phase (the core) in progress.** Layers above the core are
proposed and not yet reflected in the directory layout.

## Aim

Constructive, computational mathematics in dependent type theory: every core theorem free of
`Classical.choice`, existence carried as data where it matters, and key results evaluable.
Mathlib is used as a classical reference layer and connected by explicit bridge lemmas, never
as the foundation.

## Layers

```
L0  Core            ℕ ℤ ℚ, decision procedures, factoring, Nat.log/sqrt   no Mathlib, K0/K1
L1  Analysis        constructive ℝ, ℂ, series, integrals, holomorphy        no Mathlib
L2  NumberTheory    ζ, ξ, L-functions, zero counting, PNT, elliptic curves  no Mathlib
L3  Certificates    generated data + checkers (zeros, BSD), produced by scripts
L4  Bridge          constructive ↔ Mathlib correspondences (only place both meet)
L5  Classical       Mathlib-stated results, as corollaries through L4 where possible
──  Applications    ARC, AIML, Biology, Symbols, Synthesis, Physics, …  (may import anything)
──  Coq tree        kept intact as the reference oracle
```

Rules:

1. Imports point downwards only. L0–L3 never import Mathlib or anything above them.
2. Axiom budget per layer: L0–L3 within `[propext, Quot.sound]` (tiers below); L4–L5 may use
   `Classical.choice`, and their guards say so.
3. Modules are organised by mathematical subject, not by provenance or history. Provenance lives
   in `ORACLE:` lines and in `docs/migration/`.
4. A theorem is proved once. Where a constructive and a classical proof of the same fact exist,
   the classical statement becomes a corollary through L4.

## Computability tiers

| Tier | Meaning |
|---|---|
| K0 | no axioms; reduces in the kernel |
| K1 | `propext`, `Quot.sound` only; constructive, but reduction can get stuck |
| K2 | K1, and existence results in the core are data (subtype/Σ), not `Prop` `∃` |
| K3 | K2, and flagship results have an `#eval` test that runs the computation |

## The core today

`lean/scripts/check_core.py` (run from `lean/`) reports, for the current core areas
(`Core`, `PureReal`, `Constructive`, `TypeSys`, `Factor`), how many modules build without
Mathlib anywhere in their import closure, and the gateway imports that pull Mathlib in.

First measurement (2026-12-14): 1,372 of 4,512 core modules are Mathlib-free. `PureReal` is
already clean (1,327 of 1,330). All 3,119 `Constructive` modules are tainted, almost entirely
through one line, `import Mathlib.Tactic.Ring` in `Constructive/Rat.lean`, and through five
`Factor` modules. Lean core's `grind` cannot replace `ring` here: its proofs use
`Classical.choice` even for `1 = 1`.

## Phases

| Phase | What | Moves files? |
|---|---|---|
| 0 | This document and `check_core.py` | no |
| 1 | Make the core Mathlib-free: a choice-free `ring` tactic, then cut the gateway imports | no |
| 2 | Generated certificates into L3 | yes |
| 3 | Restructure `Constructive`/`PureReal` into subject directories | yes |
| 4 | Separate Lake packages, so the layering is enforced by the build | yes |
| 5 | Reconcile `Spectral` with the constructive theory through bridges | mostly new proofs |
| 6 | Applications out; Coq tree placement | yes |

Phases that move files need explicit approval each time.
