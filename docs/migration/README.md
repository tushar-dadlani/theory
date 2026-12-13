# Coq → Lean migration: where everything went

Every Coq/Rocq directory of the repo now has a home in `lean/TDLean/`. Each `.v` file has a disposition: ported, corrected, not ported with a stated reason, or duplicate. The Coq sources stay in place as the oracle. Ported declarations cite them with `ORACLE:` lines, which `td-mcp coverage` reads.

## Coq directories

Each disposition below is a ledger section in `lean/LEDGER.md`. Guard files are in `lean/TDLean/Audit/`.

| Coq directory | Lean area(s) | Disposition | Guards |
|---|---|---|---|
| `00-foundations/` | `Foundations/` | §3.4 and §3.8, `wave_synthesis_ladder.md` | `FoundationsWave1` |
| `01-symbol-point/` … `04-symbol-square/` | `Symbols/` | §3.4 (wave 1) and §3.8 (wave 2) | `SymbolsWave1`, `SymbolsWave2` |
| `05-higher-symbols/` | `Symbols/` (`HigherTables`, `HigherCounts`, `TheoryTower`) | §3.9, `wave_packages_category_higher.md` | `SymbolsWave3` |
| `06-synthesis/` | `Synthesis/` | §3.8 | `SynthesisWave1` |
| `packages/` | `Packages/` | §3.9 | `PackagesWave1` |
| `category-topos/` | `Category/` | §3.9 | `CategoryWave1` |
| `number-systems/`, `crypto/` | `NumberTheory/` | §3.5 | `NumberTheoryWave2` |
| `number-theory/` | `NumberTheory/` (retired earlier; see `number-theory/RETIRED.md`) | §3.4–§3.5 | — |
| `spectral-theory/` | `Spectral/`, `Constructive/`, `PureReal/`, `Zeta/`, `PNT/`, … | §3.1–§3.3, over many waves; §3.14b (Ξ Hadamard factorisation and zero counting), `wave_spectral_xi.md` | `SpectralWave*`, `SpectralXiWave1`, `ConstructiveWave*`, `PureRealWave*` |
| `geometry-metric/` | `Geometry/` | §3.10, `wave_geometry_sat_millennium.md` | `GeometryWave1` |
| `complexity-sat/` | `Complexity/` | §3.10 | `ComplexityWave1` |
| `millennium-problems/` | `Millennium/` (`OctonionTable`, `TowerCollapse`, `CoqHyps`, …) | §3.10 | `MillenniumWave11` |
| `ai-ml/` | `AIML/` | §3.11, `wave_aiml_physics_cascade.md` | `AIMLWave1` |
| `physics/` | `Physics/` | §3.11 | `PhysicsWave1` |
| `cascade/` | `Cascade/` | §3.11 | `CascadeWave1` |
| `experiments/plddt_spectral/coq/` | `Experiments/` | §3.11 | `ExperimentsWave1` |
| `arc-agi/` | `ARC/` | §3.12, `wave_arc_biology.md` | `ARCWave1`, `ARCWave2` |
| `biology/` | `Biology/` | §3.12 | `BiologyWave1` |

## What the migration found

The individual write-ups have the details.

- **The Coq development often states less than its names claim.**
  - No Coq file proves anything about a Millennium problem.
  - No ARC solver says anything about a grid it has not seen.
  - `biology/` never states the genetic code.
- **A large share of the Coq is inconsistent:** about 80 axiom sets or closed admits across the waves prove `False`. Each is refuted by a named Lean theorem.
- **The honest mathematical core of each area is now proved in Lean, often for the first time.** Examples:
  - Lawvere's fixed-point theorem;
  - the CRT isomorphism ℤ/2 × ℤ/3 ≅ ℤ/6;
  - the row-stochasticity and permutation behaviour of real attention;
  - zero total internal Newtonian force;
  - |GL(3, 𝔽₂)| = 168;
  - the explicit 64-codon table.
- **Coq axioms never became Lean axioms or `sorry`.** Each one was:
  - proved;
  - refuted;
  - or carried as an explicit, unasserted hypothesis (`…Hyp`, `…Conjecture`, structure fields).

## Rules every port follows

These are the rules of `lean/LEDGER.md` §1–§2:
- no `sorry`, `axiom`, `opaque`, `unsafe` or `native_decide`;
- in-file or wave-file `#guard_msgs in #print axioms` guards;
- tier L1 (`[propext, Classical.choice, Quot.sound]`) or better.

## Result-level closure

Every individual Coq result now has an outcome, not only every file. 16,126 of 16,833 results are named by a Lean `ORACLE:` line. The other 707 each have a row in `dispositions/<dir>.tsv`: file, line, Coq name, verdict, and the Lean declaration or the reason. The verdicts are PORTED, TABLE, COVERED, FALSE, DUPLICATE and NOT-PORTED.

To re-check the whole repo, run `python3 lean/scripts/check_dispositions.py`. Ledger sections §3.14a–c cover the last 33 spectral-theory files, and §3.15–§3.21 cover the result-level waves. Each wave has a write-up named `wave_unnamed_*.md`.
