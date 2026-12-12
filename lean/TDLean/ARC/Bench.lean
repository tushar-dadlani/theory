/-
  TDLean.ARC.Bench -- the benchmark pipeline of `arc-agi/ARC2_*Benchmark.v`: parser, solvers,
  transform AST, detectors, and the claims of the single-family benchmark files.

  ORACLE: arc-agi/ARC2_Benchmark.v, arc-agi/ARC2_ComponentBenchmark.v,
          arc-agi/ARC2_NegativeBenchmark.v, arc-agi/ARC2_PerformanceBenchmark.v

  WHAT THE ROCQ FILES PROVE. Every benchmark theorem is `reflexivity` on a hand-written
  task: parse a `RawTask`, run a solver, compare with an expected list. The solvers are
  * `demo_lookup_solver` (`ARC2_Benchmark.v`): if the test grid equals a demo input, return
    that demo's output, otherwise return the test unchanged;
  * `kleisli_full` (all other files): the same lookup, and on a miss the transform read
    off the demos (`ARC2_ComponentBenchmark.v`: from the first demo only; the others: the
    composite of the transforms detected in all demos, see `BenchCompositional`).
  Tasks 1-4 of `ARC2_Benchmark.v`, `taskN6`, and `taskF` of the corpus file have their test
  equal to a demo input, so their "correctness" is the lookup returning what it was given.

  HERE.
  * `parseGrid_eq`: parsing succeeds exactly on grids with entries `< 10`, and then agrees
    with the total `deserializeGrid` (Rocq checks three rejected literals).
  * `lookupThen_bind`: for EVERY fallback `f`, a lookup-first solver returns the output of the
    first demo whose input equals the test; the fallback is never consulted on demo inputs.
    This is the general form of `task1..4_solver_correct`, `taskN6_correct`, `taskF_correct`.
  * The component benchmark: `count_to_color`, described as "the BFS-based scalar reduction"
    of connected components, counts nonzero CELLS (`countToColor_not_components`), and its
    count is reduced mod nothing: ten or more cells serialise to colour 0, so the bound
    solver answers `[[C0]]` exactly as on an empty grid (`component_count_overflow`).
  * Negative benchmark: the "totality" theorems are `∃ y, f x = y` (true of every Lean/Rocq
    function); `taskN7`'s demos, called "inconsistent", are both explained by `rotate_180`
    (`taskN7_demos_consistent`), while the solver answers with `flip_v` (`taskN7_answer`).
  * Performance benchmark: `transpose ∘ transpose = id` at sizes 5-50 follows from the
    general `ARC.transpose_transpose`; the "worst-case miss" `cascade_30_unknown` is not a
    miss: `(x + 100) mod 10 = x` on colours, so its output grid IS its input and the
    detector stops at the first (identity) test (`cascade_out_eq`).
-/
import TDLean.ARC.Grid
import Mathlib.Data.List.Basic

namespace TDLean.ARC.Bench

open TDLean.ARC

/-! ## Parsing (`ARC2_Benchmark.v` Part 1) -/

/-- ORACLE: arc-agi/ARC2_Benchmark.v : RawTask, RawDemo -/
structure RawTask where
  train : List (Grid × Grid)
  test : List Grid

/-- ORACLE: arc-agi/ARC2_Benchmark.v : parse_row -/
def parseRow : List Nat → Option (List Color10)
  | [] => some []
  | x :: rest =>
      match natToColor x, parseRow rest with
      | some c, some cs => some (c :: cs)
      | _, _ => none

/-- ORACLE: arc-agi/ARC2_Benchmark.v : parse_grid -/
def parseGrid : Grid → Option CGrid
  | [] => some []
  | r :: rest =>
      match parseRow r, parseGrid rest with
      | some cr, some crest => some (cr :: crest)
      | _, _ => none

/-- ORACLE: arc-agi/ARC2_Benchmark.v : parse_demos, parse_demo -/
def parseDemos : List (Grid × Grid) → Option (List Demo)
  | [] => some []
  | (i, o) :: rest =>
      match parseGrid i, parseGrid o, parseDemos rest with
      | some gi, some go, some ds => some ((gi, go) :: ds)
      | _, _, _ => none

/-- ORACLE: arc-agi/ARC2_Benchmark.v : parse_tests -/
def parseTests : List Grid → Option (List CGrid)
  | [] => some []
  | t :: rest =>
      match parseGrid t, parseTests rest with
      | some g, some gs => some (g :: gs)
      | _, _ => none

/-- ORACLE: arc-agi/ARC2_Benchmark.v : parse_task -/
def parseTask (rt : RawTask) : Option Task :=
  match parseDemos rt.train, parseTests rt.test with
  | some ds, some ts => some ⟨ds, ts⟩
  | _, _ => none

/-- ORACLE: arc-agi/ARC2_Benchmark.v -- auxiliary to this port -/
theorem natToColor_eq (x : Nat) :
    natToColor x = if x < 10 then some (natToColorTotal x) else none := by
  obtain _|_|_|_|_|_|_|_|_|_|n := x <;> rfl

/-- ORACLE: arc-agi/ARC2_Benchmark.v : parse_row -/
theorem parseRow_eq (xs : List Nat) :
    parseRow xs = if ∀ x ∈ xs, x < 10 then some (xs.map natToColorTotal) else none := by
  induction xs with
  | nil => simp [parseRow]
  | cons x xs ih =>
      rw [parseRow, natToColor_eq, ih]
      by_cases hs : ∀ y ∈ xs, y < 10
      · rw [if_pos hs]; by_cases hx : x < 10
        · simp only [hx, if_true]
          rw [if_pos (by simpa [hx] using hs)]; rfl
        · simp [hx]
      · rw [if_neg hs]; by_cases hx : x < 10 <;> simp [hx, hs]

/-- Parsing a grid succeeds exactly when every entry is `< 10`, and then it is the total
  `deserializeGrid`. Rocq checks only `parse_row [10] = None`, `parse_grid [[1;10]] = None`.
  ORACLE: arc-agi/ARC2_NegativeBenchmark.v : parse_row_rejects_high, parse_grid_rejects_with_high,
  parse_grid_empty -/
theorem parseGrid_eq (g : Grid) :
    parseGrid g = if ∀ r ∈ g, ∀ x ∈ r, x < 10 then some (deserializeGrid g) else none := by
  induction g with
  | nil => simp [parseGrid, deserializeGrid]
  | cons r g ih =>
      rw [parseGrid, parseRow_eq, ih]
      by_cases hs : ∀ s ∈ g, ∀ x ∈ s, x < 10
      · rw [if_pos hs]
        by_cases hr : ∀ x ∈ r, x < 10
        · rw [if_pos hr, if_pos (by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hr, hs⟩)]
          simp [deserializeGrid]
        · rw [if_neg hr]; simp [hr]
      · rw [if_neg hs]
        by_cases hr : ∀ x ∈ r, x < 10
        · rw [if_pos hr]; simp [hs]
        · rw [if_neg hr]; simp [hr]

/-! ## Solvers -/

/-- ORACLE: arc-agi/ARC2_Benchmark.v : NatSolver -/
abbrev NatSolver := List NatDemo → Grid → Grid

/-- Lookup first, then a fallback `f`. Every benchmark solver has this shape.
  ORACLE: arc-agi/ARC2_ComponentBenchmark.v : kleisli_full -/
def lookupThen (f : NatSolver) : NatSolver := fun ds t =>
  match demoLookup ds t with
  | some g => g
  | none => f ds t

/-- ORACLE: arc-agi/ARC2_Benchmark.v : demo_lookup_solver -/
def demoLookupSolver : NatSolver := lookupThen (fun _ t => t)

/-- ORACLE: arc-agi/ARC2_Benchmark.v : kleisli_color_solver -/
def kleisliColorSolver : Solver := bindSolver demoLookupSolver

/-- ORACLE: arc-agi/ARC2_Benchmark.v : solve_raw_task -/
def solveRaw (s : Solver) (rt : RawTask) : List CGrid :=
  match parseTask rt with
  | some t => runTask s t
  | none => []

/-- ORACLE: arc-agi/ARC2_Benchmark.v -- auxiliary to this port -/
theorem serializeGrid_injective : Function.Injective serializeGrid := fun a b h => by
  rw [← deserialize_serialize a, h, deserialize_serialize]

/-- **The lookup is the whole story on demo inputs.** For EVERY fallback `f`, the bound
  lookup-first solver returns the output of the first demo whose input equals the test, and
  consults `f` only when no demo input equals the test.
  ORACLE: arc-agi/ARC2_Benchmark.v : task1_solver_correct, task2_solver_correct,
  task3_solver_correct, task4_solver_correct -/
theorem lookupThen_bind (f : NatSolver) (ds : List Demo) (test : CGrid) :
    bindSolver (lookupThen f) ds test =
      match ds.find? (fun d => d.1 == test) with
      | some d => d.2
      | none => deserializeGrid (f (serializeDemos ds) (serializeGrid test)) := by
  have hp : ((fun d : NatDemo => d.1 == serializeGrid test) ∘
      (fun d : Demo => (serializeGrid d.1, serializeGrid d.2))) = fun d => d.1 == test := by
    funext d
    simp [serializeGrid_injective.eq_iff]
  simp only [bindSolver, lookupThen, demoLookup_eq, serializeDemos, List.find?_map, hp]
  cases ds.find? (fun d => d.1 == test) <;> simp [deserialize_serialize]

/-- On a demo input the answer is independent of the fallback.
  ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN6_correct -/
theorem lookupThen_demo_input (f : NatSolver) (ds : List Demo) (d : Demo) (hd : d ∈ ds) :
    ∃ d' ∈ ds, d'.1 = d.1 ∧ bindSolver (lookupThen f) ds d.1 = d'.2 := by
  rw [lookupThen_bind]
  cases h : ds.find? (fun e => e.1 == d.1) with
  | none =>
      have := List.find?_eq_none.1 h d hd
      simp at this
  | some e =>
      exact ⟨e, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩

/-! ## `ARC2_Benchmark.v`: the five tasks -/

/-- ORACLE: arc-agi/ARC2_Benchmark.v : task1_raw -/
def task1 : RawTask := ⟨[([[1, 2], [2, 1]], [[1, 2], [2, 1]])], [[[1, 2], [2, 1]]]⟩
/-- ORACLE: arc-agi/ARC2_Benchmark.v : task2_raw -/
def task2 : RawTask := ⟨[([[1, 2], [3, 4]], [[5, 6], [7, 8]])], [[[1, 2], [3, 4]]]⟩
/-- ORACLE: arc-agi/ARC2_Benchmark.v : task3_raw -/
def task3 : RawTask :=
  ⟨[([[1, 1], [1, 1]], [[2, 2], [2, 2]]), ([[3, 3], [3, 3]], [[4, 4], [4, 4]])], [[[3, 3], [3, 3]]]⟩
/-- ORACLE: arc-agi/ARC2_Benchmark.v : task4_raw -/
def task4 : RawTask := ⟨[([[1]], [[5]]), ([[2]], [[6]])], [[[1]], [[2]]]⟩
/-- ORACLE: arc-agi/ARC2_Benchmark.v : task5_raw -/
def task5 : RawTask := ⟨[([[1, 1]], [[2, 2]])], [[[7, 8, 9]]]⟩
/-- ORACLE: arc-agi/ARC2_Benchmark.v : task_invalid -/
def taskInvalid : RawTask := ⟨[([[10]], [[11]])], [[[1]]]⟩

open Color10 in
/-- All five end-to-end claims and the rejection, by evaluation. Tasks 1-4 are instances of
  `lookupThen_bind` (test = a demo input); task 5 is the pass-through.
  ORACLE: arc-agi/ARC2_Benchmark.v : ARC_BENCHMARK_OK, solve_raw_task1, solve_raw_task2,
  solve_raw_task3, solve_raw_task4, solve_raw_task5, solve_invalid_returns_empty,
  task_invalid_parse_fails -/
theorem benchmark_ok :
    solveRaw kleisliColorSolver task1 = [[[C1, C2], [C2, C1]]] ∧
    solveRaw kleisliColorSolver task2 = [[[C5, C6], [C7, C8]]] ∧
    solveRaw kleisliColorSolver task3 = [[[C4, C4], [C4, C4]]] ∧
    solveRaw kleisliColorSolver task4 = [[[C5]], [[C6]]] ∧
    solveRaw kleisliColorSolver task5 = [[[C7, C8, C9]]] ∧
    (parseTask taskInvalid).isNone ∧ solveRaw kleisliColorSolver taskInvalid = [] := by
  decide

/-- Off the demos, `demo_lookup_solver` is the identity: it learns nothing.
  ORACLE: arc-agi/ARC2_Benchmark.v : task5_solver_correct, demo_lookup_solver -/
theorem demoLookupSolver_miss (ds : List Demo) (test : CGrid)
    (h : ∀ d ∈ ds, d.1 ≠ test) : kleisliColorSolver ds test = test := by
  unfold kleisliColorSolver demoLookupSolver
  rw [lookupThen_bind]
  rw [List.find?_eq_none.2 (fun d hd => by simpa using h d hd)]
  exact deserialize_serialize test

/-! ## The transform AST and the three detectors -/

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : count_nonzero_row -/
def countNonzeroRow : List Nat → Nat
  | [] => 0
  | x :: rest => (if x = 0 then 0 else 1) + countNonzeroRow rest

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : count_nonzero_grid -/
def countNonzero : Grid → Nat
  | [] => 0
  | r :: rest => countNonzeroRow r + countNonzero rest

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : count_to_color -/
def countToColor (g : Grid) : Grid := [[countNonzero g]]

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : fill_background, fill_row -/
def fillBackground (target : Nat) (g : Grid) : Grid :=
  g.map (List.map (fun c => if c = 0 then target else c))

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : first_nonzero_row -/
def firstNonzeroRow : List Nat → Nat
  | [] => 0
  | x :: rest => if x = 0 then firstNonzeroRow rest else x

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : first_nonzero_grid -/
def firstNonzero : Grid → Nat
  | [] => 0
  | r :: rest => if firstNonzeroRow r = 0 then firstNonzero rest else firstNonzeroRow r

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : fill_with_first -/
def fillWithFirst (g : Grid) : Grid := fillBackground (firstNonzero g) g

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : recolor_uniform, recolor_uniform_row -/
def recolorUniform (target : Nat) (g : Grid) : Grid :=
  g.map (List.map (fun c => if c = 0 then 0 else target))

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : recolor_to_first -/
def recolorToFirst (g : Grid) : Grid := recolorUniform (firstNonzero g) g

/-- The union of the `Transform` types of the benchmark files (`ARC2_MixedBenchmark.v` has
  all eleven constructors; the others use a subset).
  ORACLE: arc-agi/ARC2_MixedBenchmark.v : Transform -/
inductive Transform
  | id | flipH | flipV | rot90 | rot180 | rot270 | transpose
  | countToColor | fillWithFirst | recolorToFirst
  | compose (a b : Transform)
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : eval, arc_compose -/
def eval : Transform → Grid → Grid
  | .id => fun g => g
  | .flipH => ARC.flipH
  | .flipV => ARC.flipV
  | .rot90 => rotate90
  | .rot180 => rotate180
  | .rot270 => rotate270
  | .transpose => ARC.transpose
  | .countToColor => Bench.countToColor
  | .fillWithFirst => Bench.fillWithFirst
  | .recolorToFirst => Bench.recolorToFirst
  | .compose a b => fun g => eval a (eval b g)

/-- The D₄ detector of `ARC2_CompositionalBenchmark.v`, `ARC2_CorpusBenchmark.v`,
  `ARC2_NegativeBenchmark.v`, `ARC2_PerformanceBenchmark.v` (same order in all four).
  ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : demo_to_transform -/
def detectGeo (i o : Grid) : Transform :=
  if gridEqb i o then .id
  else if gridEqb o (ARC.flipH i) then .flipH
  else if gridEqb o (ARC.flipV i) then .flipV
  else if gridEqb o (rotate180 i) then .rot180
  else if gridEqb o (ARC.transpose i) then .transpose
  else if gridEqb o (rotate90 i) then .rot90
  else if gridEqb o (rotate270 i) then .rot270
  else .id

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : demo_to_transform -/
def detectComp (i o : Grid) : Transform :=
  if gridEqb i o then .id
  else if gridEqb o (countToColor i) then .countToColor
  else if gridEqb o (fillWithFirst i) then .fillWithFirst
  else if gridEqb o (recolorToFirst i) then .recolorToFirst
  else .id

/-- ORACLE: arc-agi/ARC2_MixedBenchmark.v : demo_to_transform -/
def detectMixed (i o : Grid) : Transform :=
  match detectGeo i o with
  | .id => if gridEqb i o then .id else detectComp i o
  | t => t

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : compose_list -/
def composeList : List Transform → Transform
  | [] => .id
  | [t] => t
  | t :: rest => .compose t (composeList rest)

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : multi_demo_to_transform, demos_to_transforms -/
def multiPlan (det : Grid → Grid → Transform) (ds : List NatDemo) : Transform :=
  composeList (ds.map (fun p => det p.1 p.2))

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : demos_first_transform -/
def firstPlan (det : Grid → Grid → Transform) : List NatDemo → Transform
  | [] => .id
  | (i, o) :: _ => det i o

/-- ORACLE: arc-agi/ARC2_CompositionalBenchmark.v : kleisli_full, kleisli_color_full -/
def kleisliFull (plan : List NatDemo → Transform) : Solver :=
  bindSolver (lookupThen (fun ds t => eval (plan ds) t))

/-! ## `ARC2_ComponentBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : kleisli_color_full -/
def componentSolver : Solver := kleisliFull (firstPlan detectComp)

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : taskCO1_raw -/
def taskCO1 : RawTask := ⟨[([[0, 1, 0], [1, 0, 1]], [[3]])], [[[0, 2, 2], [2, 0, 0]]]⟩
/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : taskCO2_raw -/
def taskCO2 : RawTask := ⟨[([[1, 1, 1], [1, 1, 1]], [[6]])], [[[2, 0, 2, 0], [0, 2, 0, 2]]]⟩
/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : taskCO3_raw -/
def taskCO3 : RawTask := ⟨[([[3, 0, 0], [0, 0, 0]], [[3, 3, 3], [3, 3, 3]])], [[[5, 0], [0, 0]]]⟩
/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : taskCO4_raw -/
def taskCO4 : RawTask := ⟨[([[2, 0], [0, 2]], [[2, 2], [2, 2]])], [[[7, 0, 7], [0, 7, 0]]]⟩
/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : taskCO5_raw -/
def taskCO5 : RawTask := ⟨[([[1, 0, 2], [0, 3, 0]], [[1, 0, 1], [0, 1, 0]])], [[[5, 6], [7, 0]]]⟩
/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : taskCO6_raw -/
def taskCO6 : RawTask := ⟨[([[1, 0, 0]], [[1]])], [[[1, 0, 0]]]⟩

open Color10 in
/-- The six end-to-end claims and the five detections, by evaluation. CO6 is a lookup.
  ORACLE: arc-agi/ARC2_ComponentBenchmark.v : COMPONENT_BENCHMARK_OK, taskCO1_correct,
  taskCO2_correct, taskCO3_correct, taskCO4_correct, taskCO5_correct, taskCO6_correct,
  taskCO1_demo_is_count, taskCO3_demo_is_fill, taskCO5_demo_is_recolor -/
theorem component_benchmark_ok :
    solveRaw componentSolver taskCO1 = [[[C3]]] ∧
    solveRaw componentSolver taskCO2 = [[[C4]]] ∧
    solveRaw componentSolver taskCO3 = [[[C5, C5], [C5, C5]]] ∧
    solveRaw componentSolver taskCO4 = [[[C7, C7, C7], [C7, C7, C7]]] ∧
    solveRaw componentSolver taskCO5 = [[[C5, C5], [C5, C0]]] ∧
    solveRaw componentSolver taskCO6 = [[[C1]]] ∧
    detectComp [[0, 1, 0], [1, 0, 1]] [[3]] = .countToColor ∧
    detectComp [[1, 1, 1], [1, 1, 1]] [[6]] = .countToColor ∧
    detectComp [[3, 0, 0], [0, 0, 0]] [[3, 3, 3], [3, 3, 3]] = .fillWithFirst ∧
    detectComp [[2, 0], [0, 2]] [[2, 2], [2, 2]] = .fillWithFirst ∧
    detectComp [[1, 0, 2], [0, 3, 0]] [[1, 0, 1], [0, 1, 0]] = .recolorToFirst := by
  decide

/-- `count_to_color` (banner: "the BFS-based scalar reduction" of connected components)
  counts nonzero CELLS: `[[1,1]]` (one component) and `[[1,0,1]]` (two components) both
  give 2. ORACLE: arc-agi/ARC2_ComponentBenchmark.v : count_to_color -/
theorem countToColor_not_components :
    countToColor [[1, 1]] = [[2]] ∧ countToColor [[1, 0, 1]] = [[2]] := by decide

/-- A count of 10 or more cannot be a colour: the bound solver answers `[[C0]]` on a
  test with ten nonzero cells, the same as on an all-zero test.
  ORACLE: arc-agi/ARC2_ComponentBenchmark.v : count_to_color, kleisli_color_full -/
theorem component_count_overflow :
    let ds : List Demo := [([[.C0, .C1, .C0], [.C1, .C0, .C1]], [[.C3]])]
    componentSolver ds [[.C1, .C1, .C1, .C1, .C1], [.C1, .C1, .C1, .C1, .C1]] = [[.C0]] ∧
    componentSolver ds [[.C0, .C0], [.C0, .C0]] = [[.C0]] := by
  decide

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : count_to_color_dims, fill_preserves_rows -/
theorem component_dims (t : Nat) (g : Grid) :
    (countToColor g).length = 1 ∧ (fillBackground t g).length = g.length := by
  simp [countToColor, fillBackground]

/-- ORACLE: arc-agi/ARC2_ComponentBenchmark.v : fill_idempotent -/
theorem fill_idempotent (t : Nat) (g : Grid) (ht : t ≠ 0) :
    fillBackground t (fillBackground t g) = fillBackground t g := by
  simp only [fillBackground, List.map_map]
  congr 1; funext r; simp only [Function.comp_apply, List.map_map]
  congr 1; funext c; by_cases hc : c = 0 <;> simp [hc, ht]

/-! ## `ARC2_NegativeBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : kleisli_color_full -/
def geoSolver : Solver := kleisliFull (multiPlan detectGeo)

/-- ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN7_raw -/
def taskN7 : RawTask :=
  ⟨[([[1, 2, 3]], [[3, 2, 1]]), ([[5, 6], [7, 8]], [[8, 7], [6, 5]])], [[[1, 2], [3, 4]]]⟩

open Color10 in
/-- The ten negative tasks, by evaluation (parse failures, empty demos, detector miss,
  lookup, empty tests, empty grid).
  ORACLE: arc-agi/ARC2_NegativeBenchmark.v : NEGATIVE_BENCHMARK_OK, taskN1_solve_empty,
  taskN2_solve_empty, taskN3_solve_empty, taskN4_correct, taskN5_correct, taskN6_correct,
  taskN8_correct, taskN9_correct, taskN10_correct, taskN5_demo_falls_back_to_identity -/
theorem negative_benchmark_ok :
    solveRaw geoSolver ⟨[([[10, 0]], [[0, 10]])], [[[1, 2]]]⟩ = [] ∧
    solveRaw geoSolver ⟨[([[1, 2]], [[15, 0]])], [[[1, 2]]]⟩ = [] ∧
    solveRaw geoSolver ⟨[([[1, 2]], [[2, 1]])], [[[1, 99]]]⟩ = [] ∧
    solveRaw geoSolver ⟨[], [[[1, 2, 3], [4, 5, 6]]]⟩ = [[[C1, C2, C3], [C4, C5, C6]]] ∧
    solveRaw geoSolver ⟨[([[1, 2], [3, 4]], [[5, 6], [7, 8]])], [[[9, 8], [7, 6]]]⟩ =
      [[[C9, C8], [C7, C6]]] ∧
    solveRaw geoSolver ⟨[([[1, 2], [3, 4]], [[5, 6], [7, 8]])], [[[1, 2], [3, 4]]]⟩ =
      [[[C5, C6], [C7, C8]]] ∧
    solveRaw geoSolver ⟨[([[1, 2], [3, 4]], [[5, 6], [7, 8]]),
      ([[2, 4], [6, 8]], [[9, 7], [5, 3]])], [[[1, 1], [1, 1]]]⟩ = [[[C1, C1], [C1, C1]]] ∧
    solveRaw geoSolver ⟨[([[1, 2]], [[2, 1]])], []⟩ = [] ∧
    solveRaw geoSolver ⟨[([[1, 2]], [[2, 1]])], [[]]⟩ = [[]] ∧
    detectGeo [[1, 2], [3, 4]] [[5, 6], [7, 8]] = .id := by
  decide

/-- With no demos every lookup-first solver is the identity (after the serialisation round
  trip). ORACLE: arc-agi/ARC2_NegativeBenchmark.v : bind_no_demos_returns_test,
  bind_no_demos_concrete, multi_demo_empty -/
theorem no_demos (plan : List NatDemo → Transform) (hplan : plan [] = .id) (test : CGrid) :
    kleisliFull plan [] test = test := by
  simp [kleisliFull, bindSolver, lookupThen, demoLookup, serializeDemos, hplan, eval,
    deserialize_serialize]

open Color10 in
/-- `taskN7` is offered as "inconsistent demos" (flip-h, then rotate-180). They are not
  inconsistent: `rotate_180` explains both, and would answer `[[4,3],[2,1]]`; the solver's
  composite `flip_h ∘ rotate_180 = flip_v` answers `[[3,4],[1,2]]` and fails demo 1.
  ORACLE: arc-agi/ARC2_NegativeBenchmark.v : taskN7_correct, taskN7_compose_structure -/
theorem taskN7_demos_consistent :
    rotate180 [[1, 2, 3]] = [[3, 2, 1]] ∧ rotate180 [[5, 6], [7, 8]] = [[8, 7], [6, 5]] ∧
    solveRaw geoSolver taskN7 = [[[C3, C4], [C1, C2]]] ∧
    eval (multiPlan detectGeo [([[1, 2, 3]], [[3, 2, 1]]), ([[5, 6], [7, 8]], [[8, 7], [6, 5]])])
      [[1, 2, 3]] ≠ [[3, 2, 1]] := by
  decide

/-! ## `ARC2_PerformanceBenchmark.v` -/

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : range -/
def prange : Nat → List Nat
  | 0 => []
  | k + 1 => prange k ++ [k % 10]

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : shifted_grid_aux -/
def shiftedGridAux : Nat → Nat → Nat → Grid
  | 0, _, _ => []
  | k + 1, w, s => (prange w).map (fun x => (x + s) % 10) :: shiftedGridAux k w (s + 1)

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : shifted_grid -/
def shiftedGrid (h w : Nat) : Grid := shiftedGridAux h w 0

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v -- auxiliary to this port -/
theorem shiftedGridAux_rect : ∀ h w s, IsRect w (shiftedGridAux h w s)
  | 0, _, _ => by simp [IsRect, shiftedGridAux]
  | h + 1, w, s => by
      intro r hr
      simp only [shiftedGridAux, List.mem_cons] at hr
      rcases hr with rfl | hr
      · have : ∀ n, (prange n).length = n := by
          intro n; induction n with
          | zero => rfl
          | succ n ih => simp [prange, ih]
        simp [this]
      · exact shiftedGridAux_rect h w (s + 1) r hr

/-- `transpose ∘ transpose = id` on every `shifted_grid h w`, all sizes at once (Rocq: four
  `reflexivity` checks at 5, 10, 30, 50, timed).
  ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : t5_refl, t10_refl, t30_refl, t50_refl,
  t5_vm, t10_vm, t30_vm, t50_vm, PERFORMANCE_BENCHMARK_OK -/
theorem shifted_transpose_transpose (h w : Nat) (hw : 0 < w) :
    ARC.transpose (ARC.transpose (shiftedGrid h w)) = shiftedGrid h w :=
  transpose_transpose (shiftedGridAux_rect h w 0) (Or.inr hw)

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : cascade_test_out -/
def cascadeOut : Grid := (shiftedGrid 30 30).map (List.map (fun x => (x + 100) % 10))

/-- `(x + 100) mod 10 = x` on colours: the "unknown demo" of the cascade-timing test equals
  its input, so the detector returns at its FIRST test (input = output), not after the six
  candidate checks the comment describes.
  ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : cascade_30_unknown -/
theorem cascade_out_eq : cascadeOut = shiftedGrid 30 30 ∧
    detectGeo (shiftedGrid 30 30) cascadeOut = .id := by
  have h : cascadeOut = shiftedGrid 30 30 := by decide +kernel
  exact ⟨h, by rw [h, detectGeo, if_pos (gridEqb_refl _)]⟩

/-- ORACLE: arc-agi/ARC2_PerformanceBenchmark.v : cascade_30_flip_h -/
theorem cascade_flipH : detectGeo (shiftedGrid 30 30) (ARC.flipH (shiftedGrid 30 30)) = .flipH := by
  decide +kernel

end TDLean.ARC.Bench
