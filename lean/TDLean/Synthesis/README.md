# TDLean.Synthesis — what the capstone layer (`06-synthesis/`) contains

**Headline: the tower the capstones run on never moves.** Every "tower converges / kernel
vanishes / one step closes the gap" result (`Capstone.v`, `GHS.v`, `Final.v`, and the ladder's
`FixedPoint.v`, `VanishingUnit.v`, `HalfBakedKernel.v`, `closed_info_system.v`) iterates
`(D, K) ↦ (D ∪ K, K \ D)` on systems with `K ⊆ D` as a field: one step empties the kernel and
leaves the domain unchanged, and the tower is constant from stage 1 (`Tower.KSystem.tower_succ_eq`).
`Capstone.v`'s `PERELMAN` is `is_sphere (tower_step F) ↔ closed_manifold F`; the only non-literal
field of `CAPSTONE` is `[0,1] \ (0,1] = {0}`. No Millennium problem is stated faithfully anywhere
in the directory: `CrossVerify.v` asserts them as axioms (three are opaque `Axiom X : Prop`), and
`Unified.v` defines "solved" as "a free real parameter is 0".

Guards: `TDLean/Audit/SynthesisWave1.lean` (tier L1 or below). Write-up:
`docs/migration/wave_synthesis_ladder.md`.

| Module | Content |
|---|---|
| `Tower` | the stationary tower; `PERELMAN` as an iff; `[0,1] \ (0,1] = {0}` and `insert p (0,1] = [0,1] ↔ p = 0`; the least element of a nonempty `ℕ`-predicate exists and is unique (strengthened `observer_exists_unique`); refutations of `MutualStabilization.v:129` and `Unified.v:103` |
| `Cores` | `GapSynthesis.v` (separation mod `q`; a fresh separating prime always exists — absent-in-Coq); `1/(n+1)` facts; `GeneratorAttractor.v` (two false admits, corrected walk); `samesamebutdifferent.v` (false admit, De Morgan); `tautology.v` (the "metric" fails the triangle inequality); `SymbolicUniverse.v` (OR = XOR, `TInt` not associative); `InterpretationTheorem.v` (the transfer theorem it never states); affine involutions; `millennium_status.v`'s reflection; `Evolution.v:97` (inconsistent axiom) and the honest descent argument |
