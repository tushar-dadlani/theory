/-
  TDLean.ARC.CoqCover20 -- the unnamed results of the seven `arc-agi/ARC2_*Benchmark.v`
  files (`Benchmark`, `ComponentBenchmark`, `CompositionalBenchmark`, `CorpusBenchmark`,
  `MixedBenchmark`, `NegativeBenchmark`, `PerformanceBenchmark`), phase 2.

  Honest summary. Almost every one of these Rocq results is `reflexivity` on a hand-written
  literal: a task parses, a demo is detected as a given transform, a count is 1, 2 or 3, a
  helper applied to a 2×2 grid gives a 2×2 grid. They are checked here as TABLE theorems by
  `decide` / `rfl` on the existing Lean objects of `TDLean.ARC.Bench` and
  `TDLean.ARC.BenchCompositional`. The few general statements (`eval` of `TF_Identity`,
  composition laws, `multi_demo_to_transform` on one demo) are definitional. The
  "cost bound" of the performance file is the literal polynomial `n*m*n*m`, with no cost
  model behind it. The six "totality" theorems of the negative benchmark (`∃ y, f x = y`)
  are vacuous and not ported (see the disposition file).
-/
import TDLean.ARC.BenchCompositional

namespace TDLean.ARC.CoqCover20

open TDLean.ARC TDLean.ARC.Bench TDLean.ARC.BenchCompositional

/-- ORACLE: arc-agi/ARC2_Benchmark.v -- auxiliary to this port -/
theorem ex_of_isSome {α : Type} {o : Option α} (h : o.isSome = true) : ∃ t, o = some t := by
  cases o with
  | none => exact Bool.noConfusion h
  | some t => exact ⟨t, rfl⟩

/-! ## `ARC2_Benchmark.v` -/

/-- ORACLE: arc-agi/ARC2_Benchmark.v : task1_parses task2_parses task3_parses task4_parses task5_parses -/
theorem benchmark_parses :
    (∃ t, parseTask task1 = some t) ∧ (∃ t, parseTask task2 = some t) ∧
    (∃ t, parseTask task3 = some t) ∧ (∃ t, parseTask task4 = some t) ∧
    (∃ t, parseTask task5 = some t) :=
  ⟨ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide), ex_of_isSome (by decide)⟩

/-- ORACLE: arc-agi/ARC2_Benchmark.v : task1_train_count task1_test_count task3_train_count task4_test_count task1_output_count task4_output_count -/
theorem benchmark_counts :
    (match parseTask task1 with | some t => t.train.length = 1 | none => False) ∧
    (match parseTask task1 with | some t => t.test.length = 1 | none => False) ∧
    (match parseTask task3 with | some t => t.train.length = 2 | none => False) ∧
    (match parseTask task4 with | some t => t.test.length = 2 | none => False) ∧
    (match parseTask task1 with
      | some t => (runTask kleisliColorSolver t).length = t.test.length | none => False) ∧
    (match parseTask task4 with
      | some t => (runTask kleisliColorSolver t).length = t.test.length | none => False) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_Benchmark.v : raw_task_demo_count -/
def rawTaskDemoCount (rt : RawTask) : Nat := rt.train.length
/-- ORACLE: arc-agi/ARC2_Benchmark.v : raw_task_test_count -/
def rawTaskTestCount (rt : RawTask) : Nat := rt.test.length

/-- ORACLE: arc-agi/ARC2_Benchmark.v : task1_stats task3_stats task4_stats -/
theorem benchmark_stats :
    (rawTaskDemoCount task1 = 1 ∧ rawTaskTestCount task1 = 1) ∧
    (rawTaskDemoCount task3 = 2 ∧ rawTaskTestCount task3 = 1) ∧
    (rawTaskDemoCount task4 = 2 ∧ rawTaskTestCount task4 = 2) := by
  decide

/-! ## `ARC2_ComponentBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : taskCO1_parses taskCO2_parses taskCO3_parses taskCO4_parses taskCO5_parses taskCO6_parses -/
theorem component_parses :
    (∃ t, parseTask taskCO1 = some t) ∧ (∃ t, parseTask taskCO2 = some t) ∧
    (∃ t, parseTask taskCO3 = some t) ∧ (∃ t, parseTask taskCO4 = some t) ∧
    (∃ t, parseTask taskCO5 = some t) ∧ (∃ t, parseTask taskCO6 = some t) :=
  ⟨ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide)⟩

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : taskCO2_demo_is_count taskCO4_demo_is_fill count_to_color_empty count_to_color_all_zero count_to_color_full_2x3 first_nonzero_row_all_zero first_nonzero_row_finds_first recolor_uniform_zero_zeros fill_with_first_all_zero recolor_to_first_all_zero -/
theorem component_table :
    detectComp [[1, 1, 1], [1, 1, 1]] [[6]] = .countToColor ∧
    detectComp [[2, 0], [0, 2]] [[2, 2], [2, 2]] = .fillWithFirst ∧
    countToColor [] = [[0]] ∧ countToColor [[0, 0], [0, 0]] = [[0]] ∧
    countToColor [[1, 1, 1], [1, 1, 1]] = [[6]] ∧
    firstNonzeroRow [0, 0, 0, 0] = 0 ∧ firstNonzeroRow [0, 0, 5, 7] = 5 ∧
    recolorUniform 0 [[1, 2], [3, 4]] = [[0, 0], [0, 0]] ∧
    fillWithFirst [[0, 0], [0, 0]] = [[0, 0], [0, 0]] ∧
    recolorToFirst [[0, 0], [0, 0]] = [[0, 0], [0, 0]] := by
  decide

/-! ## `ARC2_CompositionalBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC1_demo1_is_flip_h taskC1_demo2_is_rotate_180 taskC2_demo1_is_transpose taskC2_demo2_is_flip_h taskC4_demo1_is_rotate_90 taskC4_demo2_is_rotate_90 taskC6_demo1_is_flip_v taskC6_demo2_is_flip_v taskC7_demo1_is_identity taskC7_demo2_is_flip_h associativity_specific_grid flip_h_squared_concrete rotate_90_quad_id_concrete -/
theorem compositional_table :
    detectGeo [[1, 2, 3]] [[3, 2, 1]] = .flipH ∧
    detectGeo [[4, 5], [6, 7]] [[7, 6], [5, 4]] = .rot180 ∧
    detectGeo [[1, 2], [3, 4]] [[1, 3], [2, 4]] = .transpose ∧
    detectGeo [[5, 6, 7]] [[7, 6, 5]] = .flipH ∧
    detectGeo [[1, 2], [3, 4]] [[3, 1], [4, 2]] = .rot90 ∧
    detectGeo [[5, 6], [7, 8]] [[7, 5], [8, 6]] = .rot90 ∧
    detectGeo [[1, 1], [2, 2]] [[2, 2], [1, 1]] = .flipV ∧
    detectGeo [[3], [4], [5]] [[5], [4], [3]] = .flipV ∧
    detectGeo [[1, 2]] [[1, 2]] = .id ∧
    detectGeo [[3, 4]] [[4, 3]] = .flipH ∧
    eval (.compose .flipH (.compose .rot180 .transpose)) [[1, 2], [3, 4]] =
      eval (.compose (.compose .flipH .rot180) .transpose) [[1, 2], [3, 4]] ∧
    eval (.compose .flipH .flipH) [[1, 2, 3], [4, 5, 6]] = [[1, 2, 3], [4, 5, 6]] ∧
    eval (.compose .rot90 (.compose .rot90 (.compose .rot90 .rot90))) [[1, 2], [3, 4]] =
      [[1, 2], [3, 4]] := by
  decide

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC1_parses taskC2_parses taskC3_parses taskC4_parses taskC5_parses taskC6_parses taskC7_parses -/
theorem compositional_parses :
    (∃ t, parseTask (raw dC1 [[1, 2], [3, 4]]) = some t) ∧
    (∃ t, parseTask (raw dC2 [[1, 2, 3], [4, 5, 6]]) = some t) ∧
    (∃ t, parseTask (raw dC3 [[1, 2, 3]]) = some t) ∧
    (∃ t, parseTask (raw dC4 [[6, 7], [8, 9]]) = some t) ∧
    (∃ t, parseTask (raw dC5 [[5, 6], [7, 8]]) = some t) ∧
    (∃ t, parseTask (raw dC6 [[1, 2], [3, 4]]) = some t) ∧
    (∃ t, parseTask (raw dC7 [[1, 2, 3]]) = some t) :=
  ⟨ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide)⟩

/-- From `BenchCompositional.compose_laws` (associativity holds for all transforms).
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC5_associativity_concrete -/
theorem taskC5_assoc (g : Grid) :
    eval (.compose .flipH (.compose .rot180 .transpose)) g =
      eval (.compose (.compose .flipH .rot180) .transpose) g :=
  (compose_laws .flipH .rot180 .transpose g).1

/-- Rocq's statement is definitional (`eval` of a composite); the name's claim, that it equals
  `rotate_180`, holds on rectangular grids with a column (`ARC.rotate90_rotate90`).
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC4_equals_rotate_180 -/
theorem taskC4_rot90_twice (g : Grid) :
    eval (.compose .rot90 .rot90) g = rotate90 (rotate90 g) ∧
    (∀ {w : Nat}, IsRect w g → 0 < w → eval (.compose .rot90 .rot90) g = rotate180 g) :=
  ⟨rfl, fun hr hw => rotate90_rotate90 hr hw⟩

/-! ## `ARC2_CorpusBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskA_raw -/
def taskA : RawTask := raw CA [[2, 3, 4], [5, 6, 7]]
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskB_raw -/
def taskB : RawTask := raw CB [[2, 3], [4, 5], [6, 7]]
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskC_clean_raw -/
def taskC : RawTask := raw CC [[5, 6], [7, 8]]
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskD_raw -/
def taskD : RawTask := raw CD [[2, 3], [4, 5], [6, 7]]
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskE_raw -/
def taskE : RawTask := raw [([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])] arc007bbfb7
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskF_raw -/
def taskF : RawTask :=
  raw [([[1, 2]], [[2, 1]]), ([[3, 4, 5]], [[5, 4, 3]]), ([[6, 7]], [[7, 6]])] [[3, 4, 5]]

/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : arc_007bbfb7_input_parses taskA_parses taskB_parses taskC_parses taskD_parses taskE_parses taskF_parses -/
theorem corpus_parses :
    (∃ g, Bench.parseGrid arc007bbfb7 = some g) ∧
    (∃ t, parseTask taskA = some t) ∧ (∃ t, parseTask taskB = some t) ∧
    (∃ t, parseTask taskC = some t) ∧ (∃ t, parseTask taskD = some t) ∧
    (∃ t, parseTask taskE = some t) ∧ (∃ t, parseTask taskF = some t) :=
  ⟨ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide)⟩

open Color10 in
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskA_train1_detected taskA_train2_detected taskC_train1_detected taskC_train2_detected taskE_real_grid_parses arc_007bbfb7_input_rows taskA_has_3_train_pairs taskB_has_3_train_pairs taskC_has_3_train_pairs taskD_has_3_train_pairs taskA_has_1_test taskB_has_1_test taskC_has_1_test taskD_has_1_test -/
theorem corpus_table :
    detectGeo [[7, 8], [9, 0]] [[8, 7], [0, 9]] = .flipH ∧
    detectGeo [[1, 2, 3, 4], [5, 6, 7, 8]] [[4, 3, 2, 1], [8, 7, 6, 5]] = .flipH ∧
    detectGeo [[7, 8], [9, 0]] [[0, 9], [8, 7]] = .rot180 ∧
    detectGeo [[1, 2], [3, 4], [5, 6]] [[6, 5], [4, 3], [2, 1]] = .rot180 ∧
    Bench.parseGrid arc007bbfb7 = some [[C0, C7, C7], [C7, C7, C7], [C0, C7, C7]] ∧
    arc007bbfb7.length = 3 ∧
    taskA.train.length = 3 ∧ taskB.train.length = 3 ∧ taskC.train.length = 3 ∧
    taskD.train.length = 3 ∧
    taskA.test.length = 1 ∧ taskB.test.length = 1 ∧ taskC.test.length = 1 ∧
    taskD.test.length = 1 := by
  decide

/-! ## `ARC2_MixedBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : taskM1_demo1_is_count taskM1_demo2_is_flip_h taskM2_demo1_is_fill taskM2_demo2_is_rotate_180 taskM3_demo1_is_flip_v taskM3_demo2_is_recolor taskM4_demo1_is_transpose taskM4_demo2_is_count taskM6_demo1_is_rotate_90 taskM6_demo2_is_fill flip_h_then_count_concrete -/
theorem mixed_table :
    detectMixed [[1, 0, 2], [3, 0, 4]] [[4]] = .countToColor ∧
    detectMixed [[5, 6], [7, 8]] [[6, 5], [8, 7]] = .flipH ∧
    detectMixed [[2, 0], [0, 0]] [[2, 2], [2, 2]] = .fillWithFirst ∧
    detectMixed [[1, 2], [3, 4]] [[4, 3], [2, 1]] = .rot180 ∧
    detectMixed [[1, 2], [3, 4]] [[3, 4], [1, 2]] = .flipV ∧
    detectMixed [[1, 0, 2], [0, 3, 0]] [[1, 0, 1], [0, 1, 0]] = .recolorToFirst ∧
    detectMixed [[1, 2], [3, 4]] [[1, 3], [2, 4]] = .transpose ∧
    detectMixed [[5, 0, 6], [0, 7, 0]] [[3]] = .countToColor ∧
    detectMixed [[1, 2], [3, 4]] [[3, 1], [4, 2]] = .rot90 ∧
    detectMixed [[5, 0], [0, 0]] [[5, 5], [5, 5]] = .fillWithFirst ∧
    eval (.compose .countToColor .flipH) [[1, 0, 2], [0, 3, 0]] = [[3]] := by
  decide

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : taskM1_parses taskM2_parses taskM3_parses taskM4_parses taskM5_parses taskM6_parses -/
theorem mixed_parses :
    (∃ t, parseTask (raw M1 [[1, 0, 2], [0, 3, 0]]) = some t) ∧
    (∃ t, parseTask (raw M2 [[7, 0], [0, 0]]) = some t) ∧
    (∃ t, parseTask (raw M3 [[5, 6], [0, 7]]) = some t) ∧
    (∃ t, parseTask (raw M4 [[1, 0], [0, 1]]) = some t) ∧
    (∃ t, parseTask (raw M5 [[1, 0], [0, 1]]) = some t) ∧
    (∃ t, parseTask (raw M6 [[3, 0], [0, 0]]) = some t) :=
  ⟨ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide)⟩

/-- The mixed file's `eval` is `Bench.eval` (all eleven constructors); its composition laws
  are `BenchCompositional.compose_laws`, which names the identically stated results of
  `ARC2_CompositionalBenchmark.v`.
  ORACLE: arc-agi/ARC2_MixedBenchmark.v : mixed_compose_definition mixed_id_left mixed_id_right mixed_associativity -/
theorem mixed_laws (t1 t2 t3 : Transform) (g : Grid) :
    eval (.compose t1 t2) g = eval t1 (eval t2 g) ∧
    eval (.compose .id t1) g = eval t1 g ∧ eval (.compose t1 .id) g = eval t1 g ∧
    eval (.compose t1 (.compose t2 t3)) g = eval (.compose (.compose t1 t2) t3) g :=
  let h := compose_laws t1 t2 t3 g
  ⟨h.2.2.2, h.2.1, h.2.2.1, h.1⟩

/-! ## `ARC2_NegativeBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN1_raw -/
def taskN1 : RawTask := ⟨[([[10, 0]], [[0, 10]])], [[[1, 2]]]⟩
/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN2_raw -/
def taskN2 : RawTask := ⟨[([[1, 2]], [[15, 0]])], [[[1, 2]]]⟩
/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN3_raw -/
def taskN3 : RawTask := ⟨[([[1, 2]], [[2, 1]])], [[[1, 99]]]⟩
/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN4_raw -/
def taskN4 : RawTask := ⟨[], [[[1, 2, 3], [4, 5, 6]]]⟩
/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN5_raw -/
def taskN5 : RawTask := ⟨[([[1, 2], [3, 4]], [[5, 6], [7, 8]])], [[[9, 8], [7, 6]]]⟩
/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN6_raw -/
def taskN6 : RawTask := ⟨[([[1, 2], [3, 4]], [[5, 6], [7, 8]])], [[[1, 2], [3, 4]]]⟩
/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN8_raw -/
def taskN8 : RawTask :=
  ⟨[([[1, 2], [3, 4]], [[5, 6], [7, 8]]), ([[2, 4], [6, 8]], [[9, 7], [5, 3]])], [[[1, 1], [1, 1]]]⟩
/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN9_raw -/
def taskN9 : RawTask := ⟨[([[1, 2]], [[2, 1]])], []⟩
/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN10_raw -/
def taskN10 : RawTask := ⟨[([[1, 2]], [[2, 1]])], [[]]⟩

/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN1_parse_fails taskN2_parse_fails taskN3_parse_fails -/
theorem negative_parse_fails :
    parseTask taskN1 = none ∧ parseTask taskN2 = none ∧ parseTask taskN3 = none :=
  ⟨rfl, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN4_parses taskN5_parses taskN6_parses taskN7_parses taskN8_parses taskN9_parses taskN10_parses -/
theorem negative_parses :
    (∃ t, parseTask taskN4 = some t) ∧ (∃ t, parseTask taskN5 = some t) ∧
    (∃ t, parseTask taskN6 = some t) ∧ (∃ t, parseTask taskN7 = some t) ∧
    (∃ t, parseTask taskN8 = some t) ∧ (∃ t, parseTask taskN9 = some t) ∧
    (∃ t, parseTask taskN10 = some t) :=
  ⟨ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide), ex_of_isSome (by decide), ex_of_isSome (by decide),
    ex_of_isSome (by decide)⟩

/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN4_no_demos_means_identity taskN7_demo1_is_flip_h taskN7_demo2_is_rotate_180 taskN8_compose_structure detector_unknown_to_identity identity_preserves_arbitrary_grid -/
theorem negative_table :
    multiPlan detectGeo [] = .id ∧
    detectGeo [[1, 2, 3]] [[3, 2, 1]] = .flipH ∧
    detectGeo [[5, 6], [7, 8]] [[8, 7], [6, 5]] = .rot180 ∧
    multiPlan detectGeo [([[1, 2], [3, 4]], [[5, 6], [7, 8]]), ([[2, 4], [6, 8]], [[9, 7], [5, 3]])] =
      .compose .id .id ∧
    detectGeo [[1, 2]] [[3, 4]] = .id ∧
    eval .id [[7, 8, 9], [1, 2, 3], [4, 5, 6]] = [[7, 8, 9], [1, 2, 3], [4, 5, 6]] := by
  decide

/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN8_compose_evaluates_to_identity eval_identity_is_identity multi_demo_singleton -/
theorem negative_general (g gi go : Grid) :
    eval (.compose .id .id) g = g ∧ eval .id g = g ∧
    multiPlan detectGeo [(gi, go)] = detectGeo gi go :=
  ⟨rfl, rfl, rfl⟩

/-! ## `ARC2_PerformanceBenchmark.v` -/

/-- The "cost bound" is this literal polynomial; no cost model exists in the file.
  ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : transpose_squared_cost_bound -/
def transposeSquaredCostBound (n m : Nat) : Nat := n * m * n * m

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : transpose_squared_cost_5 transpose_squared_cost_factors -/
theorem transpose_cost_bound :
    transposeSquaredCostBound 5 5 = 625 ∧
    ∀ n, transposeSquaredCostBound n n = n * n * n * n :=
  ⟨rfl, fun _ => rfl⟩

end TDLean.ARC.CoqCover20
