# Architecture

Status: **direction agreed, first phase (the core) in progress.** Layers above the core are
proposed and not yet reflected in the directory layout.

## Aim

Constructive, computational mathematics in dependent type theory: every core theorem free of
`Classical.choice`, existence carried as data where it matters, and key results evaluable.
Mathlib is used as a classical reference layer and connected by explicit bridge lemmas, never
as the foundation.

## Organising principle

The work is organised as a stack, with mathematics divided along the six areas of Terence Tao's
*Six Math Essentials* (2026; UK edition subtitled *How to Model the World*):

```
Foundation      constructive logic: proofs are constructions, every theorem can compute
   ↓
Six essentials  Numbers · Algebra · Geometry · Probability · Analysis · Dynamics
   ↓
Algorithms      proofs read as programs: decision procedures, solvers, certificate checkers
   ↓
Simulations     algorithms run on formal models, with invariants proved for every run
   ↓
Explanations    models confronted with observed phenomena (the only step needing outside evidence)
```

Each level is built from the one below and creates demand for it: failed explanations call for
new models, simulations for new algorithms, algorithms for new theorems. One kernel checks all of
it, so trust is traced down the whole stack.

### The six essentials in this repo (2026-12-16)

| Essential | Current content | Constructive difficulty |
|---|---|---|
| Numbers | Strongest: ℕ ℤ, primes, factoring, Nat.log/sqrt, ζ, ξ, L-functions, PNT, BSD material. Choice-free ℚ queued. | mostly done |
| Algebra | `iring` normaliser, CRT, ZMod, polynomials; elliptic-curve group law still over Mathlib `CommRing` | well understood |
| Analysis | `PureReal` (1,330 modules, Mathlib-free), constructive ℝ/ℂ, series, holomorphy in `Constructive` | done well already |
| Geometry | Thin: `Geometry` (15), `Topology2D`/`Topology3D` | moderate |
| Probability | Almost absent | finite/discrete easy; measure theory hard |
| Dynamics | Almost absent as a subject (scattered iteration/flow lemmas) | discrete easy; continuous builds on Analysis |

The two essentials that simulations and explanations need most, Probability and Dynamics, are the
thinnest. Build order after the core work below: choice-free ℚ → finite probability (rational
distributions, expectation, Markov chains, on the finite counting library) → discrete dynamics
(iterated maps, orbits, invariants) → a first verified simulation → Geometry and continuous
dynamics.

## Layers (build and trust rules)

The stack above says *what* the mathematics is about; these layers say *how* each module may
depend on Mathlib and on classical axioms. The six essentials live in L0–L2.

```
L0  Core            ℕ ℤ ℚ, decision procedures, factoring, Nat.log/sqrt   no Mathlib, K0/K1
L1  Analysis        constructive ℝ, ℂ, series, integrals, holomorphy        no Mathlib
L2  Essentials      number theory, algebra, geometry, probability, dynamics no Mathlib
L3  Certificates    generated data + checkers (zeros, BSD), produced by scripts
L4  Bridge          constructive ↔ Mathlib correspondences (only place both meet)
L5  Classical       Mathlib-stated results, as corollaries through L4 where possible
──  Applications    simulations and explanations: ARC, AIML, Biology, Symbols, Physics, …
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
| 3 | Restructure into one directory per essential (Numbers, Algebra, Geometry, Probability, Analysis, Dynamics), plus Algorithms | yes |
| 4 | Separate Lake packages, so the layering is enforced by the build | yes |
| 5 | Reconcile `Spectral` with the constructive theory through bridges | mostly new proofs |
| 6 | Applications regrouped as Simulations and Explanations; Coq tree placement | yes |
| 7 | New essentials: finite Probability, discrete Dynamics, then a first verified simulation | new files only |

Phases that move files need explicit approval each time.
