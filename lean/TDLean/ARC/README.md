# TDLean.ARC — the `arc-agi/` directory

A port of all 41 Rocq files of `arc-agi/` (29 `ARC2_*.v` files plus 12 side files). Every
headline is axiom-guarded in `TDLean/Audit/ARCWave1.lean` (191 headlines) and
`TDLean/Audit/ARCWave2.lean` (140 headlines), all L1 or better, 47 axiom-free. The full
disposition of every file is in `docs/migration/wave_arc_biology.md`.

The 29 `ARC2_*.v` files are self-contained and re-declare the same primitives (`Grid` 26
times, `grid_eqb` 22 times, `transpose` 15 times, the `Color10` serialisation 14 times).
`Grid` is the one Lean copy; every other module imports it. All solvers, detectors, parsers,
grammars and BFS components are computable Lean; benchmark claims are checked by `decide` /
`decide +kernel` (never `native_decide`).

**What this is not.** No file proves anything about a test grid that is not a demo input.
Every solver is "look up the demo, else fall back", and every "solver recovers the demo"
theorem is that lookup (`Bench.lookupThen_bind`). The banner "soundness/generalisation
theorem" is false (`Soundness.ground_truth_generalization_false`); the true version needs
identifiability (`Soundness.identifiable_generalizes`). The multi-demo solvers *compose*
the per-demo transforms, so two flip demos cancel (`Homomorphism.two_flip_demos_cancel`,
`Integrated.composition_generalization_false`, `BenchCompositional.replicate_involution_even`).
None of the "category", "2-category", "Kleisli", "Gaussian unit", "Fredholm" or "sphere"
structures is the structure its name claims.

| Module | Rocq | Content |
|---|---|---|
| `Grid` | primitives of all `ARC2_*.v` | `grid_eqb` decides equality; **`transpose` is the matrix transpose on rectangular grids and an involution iff the grid is empty or has a column** (false at `[[]]`); `rotate_90` has order 4; the 8 transforms are faithful (D₄); serialisation round trips |
| `Geometry`, `GeometryBench` | `GeometricTransforms`, `GeometricBenchmark` | detection sound and complete; **transpose is `z ↦ i z̄`, not ×(1+i)/√2; D₄ ≠ ℤ[i]ˣ**; the anti-transpose is never detected; the "7 elements" are not a subgroup; 8 tasks by `decide` |
| `Fiber`, `Homomorphism` | `FiberMorphisms`, `FullHomomorphism` | fiber matrices compose for all maps, all 64 D₄ products close; N-axis anti-homomorphism; transpose not injective |
| `Gauge`, `Sphere` | `ColorGauge`, `ArcSphereProjection` | **both ColorGauge admits false** (true versions proved); D₄ colour-blind; the "sphere" is the sign table |
| `Grammar` | `Grammar`, `ColorGrammar`, `ComposeGrammar` | **both grammars accept every terminal string**; the task encoding is not injective; 4 "atomic" transforms are `id` |
| `Derivation`, `Components`, `ComponentRules` | `FunctionDerivation`, `NAxisFunctionDerivation`, `NAxisComponents`, `ComponentRules` | the F-rule generalises any recolouring but not a flip; the N-axis makes it dead code; BFS components sound (colour, bounds); "size filter" is a top-left crop; counts ≥ 10 leave `Color10` |
| `Categorical`, `TaskCategory`, `TwoCategory`, `Kleisli` | `CategoricalStructure`, `TaskCategory`, `TaskConcat`, `TwoCategory`, `TriadicCategory`, `KleisliSearch` | bind is a monoid hom only on image-preserving maps (**refuted without**); `nAxis (A ++ B) = nAxis A ∘ nAxis B`; the strict 2-category is discrete; `T_I` is the reader monad on `Bool` (lawful instance) |
| `Bench`, `BenchCompositional` | the 7 `*Benchmark.v` | parser spec; all benchmark claims by `decide`; **the composite solver fails its own demos in 7/7 compositional and 4/6 mixed tasks**; corpus task C silently replaced |
| `Soundness`, `Lifting`, `Integrated`, `Reader` | `SolverSoundness`, `SoundnessLifting`, `IntegratedSolver`, `TaskReader`, `TaskRunner` | identifiable soundness; exact Color10 conjugation; the reader is a bijection with entries `< 10` but its "CFG validation" is `true` |
| `Landscape`, `GHSBridge`, `Semiprime`, `AIMO`, `Period6`, `Fredholm` | the 12 side files | **`arc_has_unique_rule`, `feedback_converges`, `synthesize_sound`, `predicate_minimality` inconsistent**; `zero_witness` false in the set model; 3 of 4 "semiprimes" are not; `bit_length` is off by one; `process_own_remaining` proved |
