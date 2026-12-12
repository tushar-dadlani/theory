# TDLean.Cascade — the divisibility-lattice cascade (`cascade/`)

A port of `cascade/` (5 Rocq files). Headlines are guarded in `TDLean/Audit/CascadeWave1.lean`;
verdicts and dispositions are in `docs/migration/wave_aiml_physics_cascade.md`.

The Rocq development is sound as written (zero axioms, zero admits, accurate banners, a
mechanical audit), and every result is confirmed here.

| Module | Rocq | Content |
|---|---|---|
| `Tower` | `Tower.v`, `Cascade.v` | graded tower with partial bridges and decidable coherence; reachability is `AddSubmonoid.closure` of the coherent unit vectors in `ℕ →₀ ℕ`, characterised by support with no bound hypothesis (strengthened); the cascade theorem `broken_iff_orphan` |
| `Observable` | `Observable.v`, `Example.v` | positive rescaling preserves support and order but not "% depleted"; `obs_eq` is an equivalence (transitivity absent in Rocq); confinement is observable; the healthy/cancer example decided by computation |

`Audit.v` (`Print Assumptions` list) is superseded by the guard file.
