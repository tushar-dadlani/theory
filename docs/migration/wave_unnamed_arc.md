# Phase 2, group `arc`: the unnamed results of `arc-agi/`

All 691 Coq results of `arc-agi/` that the phase-2 list (`/var/tmp/unnamed/arc-agi.tsv`)
reported as unnamed have a recorded outcome in `docs/migration/dispositions/arc-agi.tsv`
(one row each, checked against the list).

New Lean: `lean/TDLean/ARC/CoqCover{1,2,3,4,10,11,12,20,30,31,32,33,34}.lean`, axiom guards
`lean/TDLean/Audit/ARCCover{same}.lean` (registered in `lean/TDLean.lean`). Tier L1 (the
area's tier): no sorry/axiom/native_decide; most guards are `[propext]`/`[propext,
Quot.sound]` or axiom-free; 21 of the 159 guards use `Classical.choice` (through existing ARC lemmas such as
`ARC.rotate90_rotate90`, `Fredholm.taskEqb`, `Homomorphism.demoLookup_append_none`). The
CoqCover30–34 and CoqCover11–12 modules are choice-free.

## Pre-named rows

The list was generated before `unnamed_results.py` read ORACLE lists continued after `,`.
With that fix, 242 of the 691 rows were already named by an ORACLE line on a theorem of the
earlier ARC wave in the same file; they are recorded as COVERED with that theorem. A
heuristic check (Coq statement universally quantified, Lean theorem without binders) found
five whose Lean theorem was only a concrete `decide` instance; these were re-proved in
general: `TaskReader identity_solver_returns_input`, `run_task_identity`,
`ColorGrammar color_phase_total` (CoqCover3), `CompositionalBenchmark
taskC4_equals_rotate_180` (CoqCover20), `IntegratedSolver two_demo_eval`,
`INTEGRATED_SOLVER_OK` (CoqCover34). The remaining pre-named rows trust the earlier wave.
13 rows named only by another file's ORACLE line (the `arc_id_*`, `mixed_*` laws,
`serialize_demos_app`) are DUPLICATE or COVERED after comparing statements.

## Counts

Total: COVERED 345, TABLE 190, PORTED 101, NOT-PORTED 36, DUPLICATE 16, FALSE 3.

| File | COVERED | TABLE | PORTED | DUPLICATE | NOT-PORTED | FALSE | Total |
|---|---|---|---|---|---|---|---|
| ARC2_Benchmark.v | 7 | 14 |  |  |  |  | 21 |
| ARC2_CategoricalStructure.v | 20 | 1 |  |  |  |  | 21 |
| ARC2_ColorGrammar.v | 4 |  | 4 |  |  |  | 8 |
| ARC2_ComponentBenchmark.v | 8 | 16 |  |  |  |  | 24 |
| ARC2_ComponentRules.v | 6 |  | 2 | 1 |  |  | 9 |
| ARC2_ComposeGrammar.v | 8 |  | 1 |  | 4 |  | 13 |
| ARC2_CompositionalBenchmark.v | 17 | 20 | 1 |  |  |  | 38 |
| ARC2_CorpusBenchmark.v | 11 | 21 |  |  |  |  | 32 |
| ARC2_FiberMorphisms.v | 47 | 10 |  |  |  |  | 57 |
| ARC2_FullHomomorphism.v | 10 | 4 |  |  |  |  | 14 |
| ARC2_FunctionDerivation.v | 2 |  | 16 | 3 | 2 |  | 23 |
| ARC2_GeometricBenchmark.v | 8 | 12 |  |  |  |  | 20 |
| ARC2_GeometricTransforms.v | 5 | 11 | 10 |  |  |  | 26 |
| ARC2_Grammar.v | 3 |  | 2 |  | 1 |  | 6 |
| ARC2_IntegratedSolver.v | 4 |  | 4 | 3 | 2 |  | 13 |
| ARC2_KleisliSearch.v | 9 |  |  |  | 1 |  | 10 |
| ARC2_MixedBenchmark.v | 17 | 17 |  | 4 |  |  | 38 |
| ARC2_NAxisComponents.v | 9 |  | 8 |  |  |  | 17 |
| ARC2_NAxisFunctionDerivation.v | 6 |  | 6 | 1 | 1 |  | 14 |
| ARC2_NegativeBenchmark.v | 12 | 16 | 2 |  | 6 |  | 36 |
| ARC2_PerformanceBenchmark.v | 1 | 1 | 1 |  |  |  | 3 |
| ARC2_SolverSoundness.v | 13 |  | 5 | 3 |  |  | 21 |
| ARC2_SoundnessLifting.v | 27 |  |  |  |  |  | 27 |
| ARC2_TaskCategory.v | 16 | 18 | 2 |  | 1 |  | 37 |
| ARC2_TaskConcat.v | 9 | 18 | 8 |  |  |  | 35 |
| ARC2_TaskReader.v | 14 |  |  | 1 | 3 |  | 18 |
| ARC2_TaskRunner.v | 6 |  | 7 |  | 3 |  | 16 |
| ARC2_TriadicCategory.v | 16 | 5 | 2 |  | 1 |  | 24 |
| ARC2_TwoCategory.v | 11 | 5 | 4 |  |  |  | 20 |
| ARC_AGI_GHS.v |  |  | 1 |  | 4 |  | 5 |
| ArcSphereProjection.v | 2 | 1 | 1 |  |  |  | 4 |
| OrderTrick.v | 2 |  | 1 |  |  |  | 3 |
| agi_bench.v |  |  |  |  | 3 |  | 3 |
| aimo3_roundtrip.v | 5 |  | 2 |  |  |  | 7 |
| aimo3_symbol_geometry.v |  |  | 6 |  | 2 |  | 8 |
| arc_6period.v | 2 |  | 2 |  |  |  | 4 |
| fredholm_arc.v | 8 |  | 3 |  | 2 | 3 | 16 |

## Findings

* **Three new false results (`fredholm_arc.v`, `CoqCover4.FR`).** `godel_step_covers_sentences`,
  `godel_sequence_lossless` (part 2, at `n = 1`) and `simultaneous_discovery` are proved in
  Rocq from the axiom `synthesize_sound`, already shown inconsistent
  (`Fredholm.synthesize_sound_inconsistent`). The statements themselves are refuted, for
  every engine and synthesis map, at a fixed-point state whose only open goal is a task with
  one input and two outputs (`*_false`). The true parts: `floor_completeness`,
  `Fredholm.godel_sequence_covers`.
* **Vacuous results (36 NOT-PORTED).** Totality theorems of the form `∃ y, f x = y`
  (negative benchmark, task runner, compose grammar, `process_*_terminates`, `solve_task_total`,
  `pipeline_total`, `or_closed`, ...); `True` and `∃ R, True` (`ARC_AGI_GHS.v`); literal
  arithmetic (`three_one_three`, `38/100 < 1`); `fun _ => true` checks
  (`*_derives_check_total`); `X = X`; `∃ op, op = w` (all of `agi_bench.v`).
* **Stronger than Rocq.** The fiber composition law for all 64 D₄ pairs (Rocq: 4);
  faithfulness for every pair of distinct elements; `tri_op` commutative and associative;
  `taskC4_equals_rotate_180` proved as named (equal to `rotate_180` on rectangular grids
  with a column), not only as two `rotate_90`s.
* **Unused hypotheses.** `bind_round_trip_is_identity` (image preservation),
  `bind_functorial_on_preserving` (only `g` needs it), `transform_consistent_demo_recovery`
  (consistency; it is the demo lookup), `idempotent_compose_id_left/right` (idempotence).
* **Content-free structure.** The "seven-symbol decomposition" theorems are record
  projections; the "Gaussian conjugations" restate the three pair-swap involutions; the
  colour-grammar terminals are a renaming of `Color10`; four of the twelve "atomic
  GridMors" of `COMPOSE_GRAMMAR_OK` are the same placeholder `id`; the involution table of
  `ARC2_GeometricTransforms.v` omits the anti-transpose; the 2-cell laws hold by proof
  irrelevance.
* **Earlier-wave naming.** Five ORACLE namings from the first ARC wave attached general
  Coq theorems to concrete `decide` checks (see above); corrected.
