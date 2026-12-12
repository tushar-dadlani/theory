/-
  TDLean.ARC.BenchCompositional -- the multi-demo benchmarks: compositional, corpus, mixed.

  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v, arc-agi/ARC2_CorpusBenchmark.v,
          arc-agi/ARC2_MixedBenchmark.v

  WHAT THE ROCQ FILES PROVE. The solver `kleisli_full` detects one transform per demo and,
  on a test that is not a demo input, applies their composite
  `compose_list [t₁; …; tₙ] = t₁ ∘ (t₂ ∘ … tₙ)`. Each file then checks, by `reflexivity`,
  that the solver's output equals an `expected` grid -- which was written down as that same
  composite applied to the test. No file checks that the composite reproduces the demos it
  was read from.

  WHAT IS TRUE (all by evaluation, `compositional_plans_fail_demos` etc.).
  * The composite of the detected transforms reproduces its own demos in NONE of the seven
    compositional tasks C1-C7, and in only 2 of the 6 mixed tasks (M2, M6, where
    `fill_with_first` absorbs the geometric step). In C1, C3, C4 and C6 a SINGLE transform
    explains every demo, and its answer on the test differs from the "expected" one:
    C3's two `flip_h` demos produce the identity, C4's two `rotate_90` demos produce
    `rotate_180`, C6's two `flip_v` demos produce the identity (`consensus_parity`).
  * In general, `n` demos of the same involution give the identity when `n` is even and the
    involution when `n` is odd (`replicate_involution_even`): the answer depends on the
    parity of the number of demos. The corpus tasks A, B, C, D use three demos each.
  * `ARC2_CorpusBenchmark.v` defines `taskC_raw`, whose third demo is a one-row grid on
    which `rotate_180` and `flip_h` agree; the detector picks `flip_h` and the solver
    answers `[[6,5],[8,7]]` instead of `[[8,7],[6,5]]` (`corpus_taskC_raw_wrong`). The file
    proves its theorems about a replacement, `taskC_clean_raw`, instead.
  * General forms of concrete Rocq checks: the AST's composition is associative and unital
    (definitional, as in Rocq); every D₄ transform fixes a `1×1` grid, so any geometric step
    after `count_to_color` is absorbed (`geometric_fixes_singleton`); the nonzero count is
    invariant under `flip_h`, `flip_v`, `rotate_180` for every grid (`count_flip_invariant`);
    `rotate_90⁴ = id` is `ARC.rotate90_four`.
-/
import TDLean.ARC.Bench
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Logic.Function.Iterate

namespace TDLean.ARC.BenchCompositional

open TDLean.ARC TDLean.ARC.Bench

/-! ## Laws of the AST -/

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : compose_associativity, compose_id_left,
  compose_id_right, eval_compose, mixed_associativity, mixed_id_left, mixed_id_right -/
theorem compose_laws (a b c : Transform) (g : Grid) :
    eval (.compose a (.compose b c)) g = eval (.compose (.compose a b) c) g ∧
    eval (.compose .id a) g = eval a g ∧ eval (.compose a .id) g = eval a g ∧
    eval (.compose a b) g = eval a (eval b g) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `compose_list` evaluates to the right fold of the evaluations.
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : compose_list, compose_list_two,
  compose_list_three, multi_demo_two_transforms -/
theorem eval_composeList : ∀ ts : List Transform,
    eval (composeList ts) = ts.foldr (fun t f => eval t ∘ f) id
  | [] => rfl
  | [t] => rfl
  | t :: u :: rest => by
      have h : composeList (t :: u :: rest) = .compose t (composeList (u :: rest)) := rfl
      rw [h, List.foldr_cons, ← eval_composeList (u :: rest)]
      rfl

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v -- auxiliary to this port -/
theorem eval_replicate (t : Transform) (n : Nat) :
    eval (composeList (List.replicate n t)) = (eval t)^[n] := by
  rw [eval_composeList]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ']

/-- `n` demos detected as the same involution compose to the identity when `n` is even.
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : flip_h_squared_id, flip_v_squared_id,
  taskC3_correct -/
theorem replicate_involution_even (t : Transform) (ht : ∀ g, eval t (eval t g) = g) (k : Nat) :
    eval (composeList (List.replicate (2 * k) t)) = id := by
  rw [eval_replicate, Function.iterate_mul]
  have h2 : (eval t)^[2] = id := funext ht
  rw [h2, Function.iterate_id]

/-- … and to the involution itself when `n` is odd.
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v -- auxiliary to this port -/
theorem replicate_involution_odd (t : Transform) (ht : ∀ g, eval t (eval t g) = g) (k : Nat) :
    eval (composeList (List.replicate (2 * k + 1) t)) = eval t := by
  rw [eval_replicate, Function.iterate_succ, Function.iterate_mul]
  have h2 : (eval t)^[2] = id := funext ht
  rw [h2, Function.iterate_id]; rfl

/-- The three involutions of D₄ on all grids.
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v -- auxiliary to this port -/
theorem involutions (g : Grid) :
    eval .flipH (eval .flipH g) = g ∧ eval .flipV (eval .flipV g) = g ∧
      eval .rot180 (eval .rot180 g) = g :=
  ⟨flipH_flipH g, flipV_flipV g, rotate180_rotate180 g⟩

/-! ## The compositional tasks -/

/-- Does a transform reproduce every demo?
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v -- auxiliary to this port -/
def Fits (t : Transform) (ds : List NatDemo) : Prop := ∀ d ∈ ds, eval t d.1 = d.2

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v -- auxiliary to this port -/
instance (t : Transform) (ds : List NatDemo) : Decidable (Fits t ds) :=
  inferInstanceAs (Decidable (∀ d ∈ ds, _))

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC1_raw -/
def dC1 : List NatDemo := [([[1, 2, 3]], [[3, 2, 1]]), ([[4, 5], [6, 7]], [[7, 6], [5, 4]])]
/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC2_raw -/
def dC2 : List NatDemo := [([[1, 2], [3, 4]], [[1, 3], [2, 4]]), ([[5, 6, 7]], [[7, 6, 5]])]
/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC3_raw -/
def dC3 : List NatDemo := [([[1, 2]], [[2, 1]]), ([[3, 4, 5]], [[5, 4, 3]])]
/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC4_raw -/
def dC4 : List NatDemo := [([[1, 2], [3, 4]], [[3, 1], [4, 2]]), ([[5, 6], [7, 8]], [[7, 5], [8, 6]])]
/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC5_raw -/
def dC5 : List NatDemo :=
  [([[1, 2, 3]], [[3, 2, 1]]), ([[4, 5], [6, 7]], [[7, 6], [5, 4]]), ([[1, 2], [3, 4]], [[1, 3], [2, 4]])]
/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC6_raw -/
def dC6 : List NatDemo := [([[1, 1], [2, 2]], [[2, 2], [1, 1]]), ([[3], [4], [5]], [[5], [4], [3]])]
/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC7_raw -/
def dC7 : List NatDemo := [([[1, 2]], [[1, 2]]), ([[3, 4]], [[4, 3]])]

/-- Lift nat demos to a raw task.
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v -- auxiliary to this port -/
def raw (ds : List NatDemo) (test : Grid) : RawTask := ⟨ds, [test]⟩

open Color10 in
/-- The seven end-to-end claims (all as Rocq states them) and the composite structures.
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : COMPOSITIONAL_BENCHMARK_OK, taskC1_correct,
  taskC2_correct, taskC3_correct, taskC4_correct, taskC5_correct, taskC6_correct,
  taskC7_correct, taskC1_compose_structure, taskC2_compose_structure,
  taskC3_compose_structure, taskC4_compose_structure, taskC5_compose_structure,
  taskC6_compose_structure, taskC7_compose_structure -/
theorem compositional_benchmark_ok :
    solveRaw geoSolver (raw dC1 [[1, 2], [3, 4]]) = [[[C3, C4], [C1, C2]]] ∧
    solveRaw geoSolver (raw dC2 [[1, 2, 3], [4, 5, 6]]) = [[[C3, C6], [C2, C5], [C1, C4]]] ∧
    solveRaw geoSolver (raw dC3 [[1, 2, 3]]) = [[[C1, C2, C3]]] ∧
    solveRaw geoSolver (raw dC4 [[6, 7], [8, 9]]) = [[[C9, C8], [C7, C6]]] ∧
    solveRaw geoSolver (raw dC5 [[5, 6], [7, 8]]) = [[[C6, C8], [C5, C7]]] ∧
    solveRaw geoSolver (raw dC6 [[1, 2], [3, 4]]) = [[[C1, C2], [C3, C4]]] ∧
    solveRaw geoSolver (raw dC7 [[1, 2, 3]]) = [[[C3, C2, C1]]] ∧
    multiPlan detectGeo dC1 = .compose .flipH .rot180 ∧
    multiPlan detectGeo dC2 = .compose .transpose .flipH ∧
    multiPlan detectGeo dC3 = .compose .flipH .flipH ∧
    multiPlan detectGeo dC4 = .compose .rot90 .rot90 ∧
    multiPlan detectGeo dC5 = .compose .flipH (.compose .rot180 .transpose) ∧
    multiPlan detectGeo dC6 = .compose .flipV .flipV ∧
    multiPlan detectGeo dC7 = .compose .id .flipH := by
  decide

/-- **The composite never reproduces its own demos** in the seven compositional tasks.
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : multi_demo_to_transform, kleisli_full -/
theorem compositional_plans_fail_demos :
    ¬ Fits (multiPlan detectGeo dC1) dC1 ∧ ¬ Fits (multiPlan detectGeo dC2) dC2 ∧
    ¬ Fits (multiPlan detectGeo dC3) dC3 ∧ ¬ Fits (multiPlan detectGeo dC4) dC4 ∧
    ¬ Fits (multiPlan detectGeo dC5) dC5 ∧ ¬ Fits (multiPlan detectGeo dC6) dC6 ∧
    ¬ Fits (multiPlan detectGeo dC7) dC7 := by
  decide

/-- In C1, C3, C4, C6 one transform explains all demos, and it answers differently from the
  "expected" output that Rocq checks (`compositional_benchmark_ok`).
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC1_correct, taskC3_correct,
  taskC4_correct, taskC6_correct, taskC4_equals_rotate_180 -/
theorem consensus_parity :
    Fits .rot180 dC1 ∧ eval .rot180 [[1, 2], [3, 4]] = [[4, 3], [2, 1]] ∧
    Fits .flipH dC3 ∧ eval .flipH [[1, 2, 3]] = [[3, 2, 1]] ∧
    Fits .rot90 dC4 ∧ eval .rot90 [[6, 7], [8, 9]] = [[8, 6], [9, 7]] ∧
    Fits .flipV dC6 ∧ eval .flipV [[1, 2], [3, 4]] = [[3, 4], [1, 2]] := by
  decide

/-- C2, C5 and C7 have no single D₄ (or component) transform fitting all demos; the composite
  does not fit them either.
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : taskC2_raw, taskC5_raw, taskC7_raw -/
theorem no_single_fit :
    ∀ t ∈ [Transform.id, .flipH, .flipV, .rot90, .rot180, .rot270, .transpose,
      .countToColor, .fillWithFirst, .recolorToFirst],
      ¬ Fits t dC2 ∧ ¬ Fits t dC5 ∧ ¬ Fits t dC7 := by
  decide

/-! ## `ARC2_CorpusBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : arc_007bbfb7_train0_input -/
def arc007bbfb7 : Grid := [[0, 7, 7], [7, 7, 7], [0, 7, 7]]

/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskA_raw -/
def CA : List NatDemo := [([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]]),
  ([[7, 8], [9, 0]], [[8, 7], [0, 9]]), ([[1, 2, 3, 4], [5, 6, 7, 8]], [[4, 3, 2, 1], [8, 7, 6, 5]])]
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskB_raw -/
def CB : List NatDemo := [([[1, 2], [3, 4], [5, 6]], [[5, 6], [3, 4], [1, 2]]),
  ([[7, 8, 9], [0, 1, 2]], [[0, 1, 2], [7, 8, 9]]), ([[3], [4], [5], [6]], [[6], [5], [4], [3]])]
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskC_raw -/
def CCraw : List NatDemo := [([[1, 2, 3], [4, 5, 6]], [[6, 5, 4], [3, 2, 1]]),
  ([[7, 8], [9, 0]], [[0, 9], [8, 7]]), ([[1, 2, 3, 4]], [[4, 3, 2, 1]])]
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskC_clean_raw -/
def CC : List NatDemo := [([[1, 2, 3], [4, 5, 6]], [[6, 5, 4], [3, 2, 1]]),
  ([[7, 8], [9, 0]], [[0, 9], [8, 7]]), ([[1, 2], [3, 4], [5, 6]], [[6, 5], [4, 3], [2, 1]])]
/-- ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskD_raw -/
def CD : List NatDemo := [([[1, 2, 3], [4, 5, 6]], [[1, 4], [2, 5], [3, 6]]),
  ([[7, 8], [9, 0], [1, 2]], [[7, 9, 1], [8, 0, 2]]), ([[3, 4], [5, 6]], [[3, 5], [4, 6]])]

open Color10 in
/-- The six corpus claims as Rocq states them, by evaluation; tasks A, B, C(clean), D are
  three demos of one involution or of `transpose` (odd count, so the composite is right:
  `replicate_involution_odd`); F is a lookup (`Bench.lookupThen_bind`).
  ORACLE: arc-agi/ARC2_CorpusBenchmark.v : CORPUS_BENCHMARK_OK, taskA_correct, taskB_correct,
  taskC_correct, taskD_correct, taskE_correct, taskF_correct, arc_007bbfb7_input_concrete,
  arc_007bbfb7_values_in_range, flip_h_arc_007bbfb7, taskA_train0_detected,
  taskB_train0_detected, taskC_train0_detected, taskD_train0_detected -/
theorem corpus_benchmark_ok :
    solveRaw geoSolver (raw CA [[2, 3, 4], [5, 6, 7]]) = [[[C4, C3, C2], [C7, C6, C5]]] ∧
    solveRaw geoSolver (raw CB [[2, 3], [4, 5], [6, 7]]) = [[[C6, C7], [C4, C5], [C2, C3]]] ∧
    solveRaw geoSolver (raw CC [[5, 6], [7, 8]]) = [[[C8, C7], [C6, C5]]] ∧
    solveRaw geoSolver (raw CD [[2, 3], [4, 5], [6, 7]]) = [[[C2, C4, C6], [C3, C5, C7]]] ∧
    solveRaw geoSolver (raw [([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])] arc007bbfb7) =
      [[[C7, C7, C0], [C7, C7, C7], [C7, C7, C0]]] ∧
    solveRaw geoSolver (raw [([[1, 2]], [[2, 1]]), ([[3, 4, 5]], [[5, 4, 3]]), ([[6, 7]], [[7, 6]])]
      [[3, 4, 5]]) = [[[C5, C4, C3]]] ∧
    Bench.parseGrid arc007bbfb7 = some [[C0, C7, C7], [C7, C7, C7], [C0, C7, C7]] ∧
    Fits (multiPlan detectGeo CA) CA ∧ Fits (multiPlan detectGeo CD) CD := by
  decide

/-- The file's own first version of task C (`taskC_raw`, defined and then abandoned): all
  three demos are `rotate_180`, but the one-row demo is detected as `flip_h`, and the solver
  answers `[[6,5],[8,7]]`, not `rotate_180`'s `[[8,7],[6,5]]`.
  ORACLE: arc-agi/ARC2_CorpusBenchmark.v : taskC_raw, taskC_expected -/
theorem corpus_taskC_raw_wrong :
    Fits .rot180 CCraw ∧ multiPlan detectGeo CCraw = .compose .rot180 (.compose .rot180 .flipH) ∧
    solveRaw geoSolver (raw CCraw [[5, 6], [7, 8]]) ≠
      [[[.C8, .C7], [.C6, .C5]]] := by
  decide

/-! ## `ARC2_MixedBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : kleisli_color_full -/
def mixedSolver : Solver := kleisliFull (multiPlan detectMixed)

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : taskM1_raw -/
def M1 : List NatDemo := [([[1, 0, 2], [3, 0, 4]], [[4]]), ([[5, 6], [7, 8]], [[6, 5], [8, 7]])]
/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : taskM2_raw -/
def M2 : List NatDemo := [([[2, 0], [0, 0]], [[2, 2], [2, 2]]), ([[1, 2], [3, 4]], [[4, 3], [2, 1]])]
/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : taskM3_raw -/
def M3 : List NatDemo :=
  [([[1, 2], [3, 4]], [[3, 4], [1, 2]]), ([[1, 0, 2], [0, 3, 0]], [[1, 0, 1], [0, 1, 0]])]
/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : taskM4_raw -/
def M4 : List NatDemo := [([[1, 2], [3, 4]], [[1, 3], [2, 4]]), ([[5, 0, 6], [0, 7, 0]], [[3]])]
/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : taskM5_raw -/
def M5 : List NatDemo :=
  [([[5, 6]], [[6, 5]]), ([[1, 0, 2], [3, 0, 4]], [[4]]), ([[1, 2], [3, 4]], [[1, 3], [2, 4]])]
/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : taskM6_raw -/
def M6 : List NatDemo := [([[1, 2], [3, 4]], [[3, 1], [4, 2]]), ([[5, 0], [0, 0]], [[5, 5], [5, 5]])]

open Color10 in
/-- The six mixed claims as Rocq states them, and the composite structures.
  ORACLE: arc-agi/ARC2_MixedBenchmark.v : MIXED_BENCHMARK_OK, taskM1_correct, taskM2_correct,
  taskM3_correct, taskM4_correct, taskM5_correct, taskM6_correct, taskM1_compose_structure,
  taskM2_compose_structure, taskM3_compose_structure, taskM4_compose_structure,
  taskM5_compose_structure, taskM6_compose_structure -/
theorem mixed_benchmark_ok :
    solveRaw mixedSolver (raw M1 [[1, 0, 2], [0, 3, 0]]) = [[[C3]]] ∧
    solveRaw mixedSolver (raw M2 [[7, 0], [0, 0]]) = [[[C7, C7], [C7, C7]]] ∧
    solveRaw mixedSolver (raw M3 [[5, 6], [0, 7]]) = [[[C0, C5], [C5, C5]]] ∧
    solveRaw mixedSolver (raw M4 [[1, 0], [0, 1]]) = [[[C2]]] ∧
    solveRaw mixedSolver (raw M5 [[1, 0], [0, 1]]) = [[[C2]]] ∧
    solveRaw mixedSolver (raw M6 [[3, 0], [0, 0]]) = [[[C3, C3], [C3, C3]]] ∧
    multiPlan detectMixed M1 = .compose .countToColor .flipH ∧
    multiPlan detectMixed M2 = .compose .fillWithFirst .rot180 ∧
    multiPlan detectMixed M3 = .compose .flipV .recolorToFirst ∧
    multiPlan detectMixed M4 = .compose .transpose .countToColor ∧
    multiPlan detectMixed M5 = .compose .flipH (.compose .countToColor .transpose) ∧
    multiPlan detectMixed M6 = .compose .rot90 .fillWithFirst := by
  decide

/-- Only M2 and M6 have a composite reproducing their own demos.
  ORACLE: arc-agi/ARC2_MixedBenchmark.v : multi_demo_to_transform -/
theorem mixed_plans_fit :
    ¬ Fits (multiPlan detectMixed M1) M1 ∧ Fits (multiPlan detectMixed M2) M2 ∧
    ¬ Fits (multiPlan detectMixed M3) M3 ∧ ¬ Fits (multiPlan detectMixed M4) M4 ∧
    ¬ Fits (multiPlan detectMixed M5) M5 ∧ Fits (multiPlan detectMixed M6) M6 := by
  decide

/-- Every D₄ transform fixes a `1×1` grid, so a geometric step after `count_to_color` is
  absorbed (Rocq: `flip_h` only, plus four `[[7]]` literals).
  ORACLE: arc-agi/ARC2_MixedBenchmark.v : geometric_absorbs_after_count, flip_h_on_1x1,
  flip_v_on_1x1, transpose_on_1x1, rotate_180_on_1x1 -/
theorem geometric_fixes_singleton (n : Nat) (g : Grid) :
    ∀ t ∈ [Transform.id, .flipH, .flipV, .rot90, .rot180, .rot270, .transpose],
      eval t [[n]] = [[n]] ∧ eval (.compose t .countToColor) g = eval .countToColor g := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v -- auxiliary to this port -/
theorem countNonzeroRow_eq (r : List Nat) :
    countNonzeroRow r = (r.map (fun x => if x = 0 then 0 else 1)).sum := by
  induction r with
  | nil => rfl
  | cons x r ih => simp [countNonzeroRow, ih]

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v -- auxiliary to this port -/
theorem countNonzero_eq (g : Grid) : countNonzero g = (g.map countNonzeroRow).sum := by
  induction g with
  | nil => rfl
  | cons r g ih => simp [countNonzero, ih]

/-- The nonzero count is invariant under `flip_h`, `flip_v`, `rotate_180` for every grid
  (Rocq: one 2×3 literal per transform).
  ORACLE: arc-agi/ARC2_MixedBenchmark.v : count_invariant_under_flip_h,
  count_invariant_under_flip_v, count_invariant_under_rotate_180, count_flip_h_invariant_demo -/
theorem count_flip_invariant (g : Grid) :
    countToColor (ARC.flipH g) = countToColor g ∧ countToColor (ARC.flipV g) = countToColor g ∧
      countToColor (rotate180 g) = countToColor g := by
  have hH : countNonzero (ARC.flipH g) = countNonzero g := by
    rw [countNonzero_eq, countNonzero_eq, ARC.flipH, List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [countNonzeroRow_eq, List.map_reverse, List.sum_reverse]
  have hV : ∀ h : Grid, countNonzero (ARC.flipV h) = countNonzero h := by
    intro h
    rw [countNonzero_eq, countNonzero_eq, ARC.flipV, List.map_reverse, List.sum_reverse]
  refine ⟨by simp [countToColor, hH], by simp [countToColor, hV], ?_⟩
  simp [countToColor, rotate180, hV, hH]

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : count_invariant_under_transpose,
  count_transpose_invariant_demo -/
theorem count_transpose_demo :
    countToColor (ARC.transpose [[1, 0, 2], [0, 3, 0]]) = countToColor [[1, 0, 2], [0, 3, 0]] := by
  decide

end TDLean.ARC.BenchCompositional
