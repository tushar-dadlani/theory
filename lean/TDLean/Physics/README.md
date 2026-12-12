# TDLean.Physics — what `physics/` actually contains

A port of `physics/` (5 Rocq files). Headlines are guarded in `TDLean/Audit/PhysicsWave1.lean`;
verdicts and dispositions are in `docs/migration/wave_aiml_physics_cascade.md`.

**What this is not.** No Rocq file defines a field, a Lagrangian, a Lie group, a position, a
mass or a force. The files are lookups in symbol tables from `05-higher-symbols/` under
particle-physics names, plus one CRT fact about orbital periods.

| Module | Rocq | Content |
|---|---|---|
| `Tables` | `three_types_particle.v`, `four_fundamental_forces.v`, `su3_gauge_field.v` | the lookups; `field3` is multiplication on `{1, −1, 0}`; **"SU(3) = Aut(Fano)" is false**: `SU(3)` is infinite (`su3_infinite`), Aut(Fano) ⊆ `S₇`, and `|GL(3, 𝔽₂)| = 168` |
| `Resonance` | `OrbitalResonanceStructure.v` | joint phase of two orbits: periods are the multiples of `lcm(T₁, T₂) = p·T₁` (least period); fills the torus iff `gcd(T₁, T₂) = 1`; **`separatrix_times_exist` (Admitted) false at `p = q = 1`**, true for `p, q ≥ 2` |
| `ThreeBody` | `TriadicThreeBody.v` | **`stable_cells_count` and the capstone (Admitted) are false** (4 `I_in` cells, not 2); `compose` is not `sym7_compose` and not associative; `Resonant` is never returned; the actual `n`-body fact: total Newtonian internal force is zero |
