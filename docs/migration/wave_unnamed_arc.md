# Phase 2, group `arc`: the unnamed results of `arc-agi/`

All 691 Coq results of `arc-agi/` that the phase-2 list (`/var/tmp/unnamed/arc-agi.tsv`)
reported as unnamed have a recorded outcome in `docs/migration/dispositions/arc-agi.tsv`
(one row each, checked against the list).

New Lean: `lean/TDLean/ARC/CoqCover{1,2,3,4,10,11,12,20,30,31,32,33,34,40}.lean`, axiom guards
`lean/TDLean/Audit/ARCCover{same}.lean` (registered in `lean/TDLean.lean`; `CoqCover40` is the
re-read below). Tier L1 (the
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
`INTEGRATED_SOLVER_OK` (CoqCover34). The remaining pre-named rows were then re-read one by one (next section).
13 rows named only by another file's ORACLE line (the `arc_id_*`, `mixed_*` laws,
`serialize_demos_app`) are DUPLICATE or COVERED after comparing statements.

## Re-read of the pre-named rows (2026-12-13)

Every row still carrying the note "already named by its ORACLE line, continued with ','"
(230 rows; together with the six re-proved above these are all pre-named rows the TSV
identifies) was re-read: the Coq statement at `arc-agi/<file>.v:<line>` against the Lean
declaration that names it. Outcome:

| outcome | rows | new verdict / declaration |
|---|---|---|
| confirmed: the named declaration states the Coq result or a stronger one | 176 | unchanged (note now "re-read 2026-12-13: same or stronger") |
| confirmed after re-pointing to an existing, exact declaration | 6 | COVERED |
| strengthened: the named declaration was weaker or different; Coq statement now proved | 47 | PORTED, `TDLean.ARC.CoqCover40.*` |
| reclassified | 1 | NOT-PORTED (vacuous) |

Typical "confirmed" cases: a general Lean theorem named for concrete Coq checks
(`Fiber.realizes` on symbolic 3×3 grids, `count_flip_invariant` for every grid), the benchmark
theorems that evaluate the same tasks, and laws proved over all inputs where Rocq proves them
over the same inputs (`Lifting.*`, `TwoCategory.strict_iff_eq`, `Homomorphism.nAxis_append`).

Strengthened (each row names the new declaration and says what the earlier one lacked):

* `ARC2_FiberMorphisms.v`: the five "in D₄" products were named on `d4_closed`, which says the
  product lies in D₄, not which element it is (`d4_products`); the ten "distinct actions on
  `test_grid`" were named on `d4_faithful`, which compares permutation tables
  (`d4_actions_faithful`, with Rocq's `apply_fiber`, all 28 pairs).
* `PERFORMANCE_BENCHMARK_OK`: the earlier naming covered conjuncts 1-4; all 13 are proved
  (`performance_benchmark_ok`).
* Specialisations: `N_preserve_fires_anywhere` was named on the rule `derive_N_rule g g` only
  (now every `Preserve` rule); `flat_map_row_length` on the instance `rs = range rows`;
  `detect_left_inverse_preserve` on `demoToTransform (g, g) = identity`, which does not
  determine the detector's answer (`Preserve`, `Identity` and `Unknown` all map to the
  identity).
* Different statement under the same name: `irule_lookup_head`, `demo_lookup_head_match`
  (the lookup, not the solver: `demoLookup_head`); `detect_flip_h_when_not_palindrome` (the
  detector, not the derived function); `apply_count_to_color_dims`,
  `apply_fill_background_default_is_id` (through `apply_component_rule`); `size_invariant_refl`
  (option-valued, not the Boolean verdict); `parse_row_singleton`, `parse_row_some`,
  `parse_row_none_means_bad`, `valid_demo_parses` (row and demo parsing, not grids or tasks);
  `zip_rows_diag`, `zip_grids_diag`; `pos_insert_preserves`; `serialize_demos_app`;
  `row_to_sentential_terminals`; `demo_input_takes_I_path`; `depth_zero_solvable` (also the
  kernel membership); `image_of_sigma_closed_under_round_trip`.
* Syntactic equations named on evaluation laws: `compose_list_three`,
  `multi_demo_two_transforms`, `multi_demo_empty`, `three_step_simplifies`, and the
  `GridMor` category laws `arc_id_left/right`, `arc_compose_assoc` (named on `eval_functor`).
* `ARC2_TaskConcat.v`: four concrete instances that the general laws give only after an
  extra step (a commutation, lookup-miss hypotheses, or `n_axis` in place of
  `task_morphism`), now evaluated as stated (`task_concat_instances`).
* `TF_unit_unbounded`, `TF_neq_TN_witness`: length witnesses, not stated by
  `carriers_distinct`.

Re-pointed (COVERED): `identity_transform_derives` (to `Grammar.identity_transform_derives`;
`marker_derives` needs `1 ≤ m`), `self_pair_is_I_phase` (to the `familyPhase` conjunct of
`CoqCover1.NA.n_axis_function_derivation_ok`), `I_apply_recovers_demo_match` and
`I_search_total_on_demos` (to `Kleisli.demoLookup_isSome`), `task3_solver_correct`,
`task4_solver_correct` (to `Bench.benchmark_ok`).

Reclassified: `ARC2_NAxisComponents.v : count_components_total` (`∃ n, count_components g =
Some n` with `count_components g := Some (length (components g))`) is vacuous, NOT-PORTED.

No pre-named row turned out false. Guards: `Audit/ARCCover40` (33 guards; 28 without
`Classical.choice`, 5 with it through mathlib list lemmas or existing ARC lemmas).

## Counts

Total: COVERED 297, TABLE 190, PORTED 148, NOT-PORTED 37, DUPLICATE 16, FALSE 3 (after the re-read below).

| File | COVERED | TABLE | PORTED | DUPLICATE | NOT-PORTED | FALSE | Total |
|---|---|---|---|---|---|---|---|
| ARC2_Benchmark.v | 7 | 14 |  |  |  |  | 21 |
| ARC2_CategoricalStructure.v | 19 | 1 | 1 |  |  |  | 21 |
| ARC2_ColorGrammar.v | 4 |  | 4 |  |  |  | 8 |
| ARC2_ComponentBenchmark.v | 8 | 16 |  |  |  |  | 24 |
| ARC2_ComponentRules.v | 4 |  | 4 | 1 |  |  | 9 |
| ARC2_ComposeGrammar.v | 4 |  | 5 |  | 4 |  | 13 |
| ARC2_CompositionalBenchmark.v | 15 | 20 | 3 |  |  |  | 38 |
| ARC2_CorpusBenchmark.v | 11 | 21 |  |  |  |  | 32 |
| ARC2_FiberMorphisms.v | 35 | 10 | 12 |  |  |  | 57 |
| ARC2_FullHomomorphism.v | 9 | 4 | 1 |  |  |  | 14 |
| ARC2_FunctionDerivation.v | 1 |  | 17 | 3 | 2 |  | 23 |
| ARC2_GeometricBenchmark.v | 8 | 12 |  |  |  |  | 20 |
| ARC2_GeometricTransforms.v | 4 | 11 | 11 |  |  |  | 26 |
| ARC2_Grammar.v | 2 |  | 3 |  | 1 |  | 6 |
| ARC2_IntegratedSolver.v | 3 |  | 5 | 3 | 2 |  | 13 |
| ARC2_KleisliSearch.v | 7 |  | 2 |  | 1 |  | 10 |
| ARC2_MixedBenchmark.v | 17 | 17 |  | 4 |  |  | 38 |
| ARC2_NAxisComponents.v | 5 |  | 11 |  | 1 |  | 17 |
| ARC2_NAxisFunctionDerivation.v | 4 |  | 8 | 1 | 1 |  | 14 |
| ARC2_NegativeBenchmark.v | 11 | 16 | 3 |  | 6 |  | 36 |
| ARC2_PerformanceBenchmark.v |  | 1 | 2 |  |  |  | 3 |
| ARC2_SolverSoundness.v | 12 |  | 6 | 3 |  |  | 21 |
| ARC2_SoundnessLifting.v | 27 |  |  |  |  |  | 27 |
| ARC2_TaskCategory.v | 16 | 18 | 2 |  | 1 |  | 37 |
| ARC2_TaskConcat.v | 5 | 18 | 12 |  |  |  | 35 |
| ARC2_TaskReader.v | 10 |  | 4 | 1 | 3 |  | 18 |
| ARC2_TaskRunner.v | 6 |  | 7 |  | 3 |  | 16 |
| ARC2_TriadicCategory.v | 14 | 5 | 4 |  | 1 |  | 24 |
| ARC2_TwoCategory.v | 11 | 5 | 4 |  |  |  | 20 |
| ARC_AGI_GHS.v |  |  | 1 |  | 4 |  | 5 |
| ArcSphereProjection.v | 2 | 1 | 1 |  |  |  | 4 |
| OrderTrick.v | 1 |  | 2 |  |  |  | 3 |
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
