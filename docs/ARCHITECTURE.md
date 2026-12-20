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

### First Dynamics, Algorithms and Simulations content (2026-12-17)

`lean/TDLean/Dynamics/Iterate.lean` is a small discrete-dynamics kit: iterates and orbits,
invariants preserved along runs, and termination of run-until-stop by a decreasing `Nat` measure,
with the fuel bound proved sufficient. On it, `lean/TDLean/Algorithms/Matching/` builds Gale–Shapley
deferred acceptance as a step function on states, proved for every input to stop within `n²`
proposals and to return a perfect, stable, proposer-optimal matching, and to be strategy-proof
for proposers (Dubins–Freedman); a decidable checker `isStable` with a soundness and completeness
proof lets anyone check a matching produced elsewhere. `lean/TDLean/Simulations/Matching.lean` runs it
on hand-written and 100 pseudo-random markets (`docs/simulations/matching.md`). Everything is
Mathlib-free, and every headline theorem is within `[propext]` (guards in
`TDLean/Audit/DynamicsMatching.lean`).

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

Phase 1, first step (2026-12-14): `lean/TDLean/Core/Ring.lean` provides `iring` and
`ilinear_combination`, a reflective ring normaliser on `Int` and `Nat` with no Mathlib, whose
proofs use `propext` only (guards in `TDLean/Audit/CoreRing.lean`). `Constructive/Rat.lean` and
`Constructive/CxMulLoc.lean` no longer import Mathlib, and 348 guards downstream of `Rat` lose
`Quot.sound`. This exposed the real dependency: reading the `.olean` files shows that 1,370 of the
3,119 `Constructive` modules use Mathlib declarations themselves. Of these, 1,294 use only
`ring`, `norm_num` numerals and `push_cast`'s `Nat.cast_*` lemmas, 13 also use
`linear_combination`, and 63 use other Mathlib lemmas. The second rung, `Constructive/Real.lean`,
is one of them, so it now imports `Mathlib.Tactic.Ring` itself, and the count moves only to
1,374 of 4,513. `EllGoodModel` and `EllMulAlg` state their results over Mathlib's `CommRing`
(and `RingHom`), so they cannot drop Mathlib without changing their statements.

Phase 1, second step (2026-12-14): `ring`, `push_cast; ring` and `ring_nf` are replaced by
`iring` and `iring_nf` (also in `Core/Ring.lean`) across `Constructive`, with statements unchanged.
The reach of this is bounded by the imports: `Factor.Primes`, `Factor.Graph`,
`Factor.Evaluation` and `Factor.Mobius` (through `NumberTheory.Symbols`) import Mathlib directly
and sit under 2,818 `Constructive` modules, so at most about 300 can be Mathlib-free until those
four are. 282 `Constructive` modules are now Mathlib-free (`check_core.py`: 1,655 of 4,515 core
modules). Another 13 have converted proofs but still see Mathlib through `Constructive/CxPolyLow`,
which keeps `import Mathlib.Tactic.Ring` because `Factor.Flow` uses Mathlib's `ring` through it.
About 630 more have converted proofs but keep their Mathlib imports, ready for when the `Factor`
gateways are cut. `CxQuarterConst` and `CxDHConst` stay on Mathlib's `ring` (their conversion did not
build), and so do the 38 modules whose converted proofs did not elaborate. 66 more keep Mathlib's `ring` inside local proof macros (they still see Mathlib through the `Factor`
gateways). Without Mathlib, `x ^ n` on `Nat` elaborates to core's
`instPowNat` rather than `Monoid.npow`, so 140 statements have a different (defeq) elaborated
type. Everything downstream (9,866 build jobs) was rebuilt against them; 108 further guards were
rewritten, each losing an axiom (94 `Quot.sound`, 14 `propext`), none gaining one.

Phase 1, third step (2026-12-17): the `Factor` gateways are split into a Mathlib-free core and a
bridge. `Factor/PrimesCore`, `GraphCore`, `EvaluationCore`, `MobiusCore`, `PureBridgeCore` and
`NumberTheory/Sym3Core` hold the declarations under their old names, proved over
`EuclidLoop.IsPrime`. `Primes`, `Graph`, `Evaluation`, `Mobius`, `Symbols` and `PureBridge` keep
only the Mathlib-typed lemmas (`Nat.Prime`, `CommMonoid`, `Equiv`, `Fintype`), reproved from the
core twins. `nextPrime` now searches up to core's factorial instead of `Nat.factorial`; its type
is unchanged. Everything that only needed the core moved to it. `Factor.Flow` and the remaining
`Constructive` modules use `iring`, a new `iset` (`Core/SetTac.lean`) replaces Mathlib's `set`,
and about 40 hidden uses of Mathlib lemmas (`Nat.cast_*`, `Nat.le_induction`, `Int.induction_on`,
`List.Nodup.*`, `split_ifs`, …) became core equivalents or small private lemmas. Mathlib-only
`set_option linter.*` lines are dropped from the Mathlib-free modules. `check_core.py` (2026-12-20,
after the full build): 4,449 of 4,533 core modules are Mathlib-free (`PureReal` and `TypeSys` all,
`Constructive` 3,059 of 3,124, `Factor` 18 of 26, `Core` 13 of 24). What remains: the eight `Factor` bridges; `EllGoodModel` and
`EllMulAlg` (statements over `CommRing`); `CxBSDpFour1`, `CxKg`, `CxBSDkFour`, `CxQ` and `CxC1b`,
which import `Millennium` modules (62 modules sit under `CxBSDpFour1`); and the `Core` modules
`Bridge`, `Division`, `Factorisation`, `FiniteBridge` and `PigeonholeChoiceFree`, which state
results with Mathlib types. Status: the full verification build is green (13,405 jobs, 2026-12-20),
`check_sorry.sh` is clean and declaration signatures are unchanged against `006ead15`. The same
branch adds the first goals (`docs/GOALS.md`): the prime number theorem with an explicit error and
Dirichlet's theorem for `q = 4`, both choice-free and Mathlib-free.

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
