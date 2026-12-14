/-
  TDLean.ARC.GeometryBench -- `arc-agi/ARC2_GeometricBenchmark.v`: the parse → detect → apply
  pipeline on eight hand-made geometric tasks.

  ORACLE: arc-agi/ARC2_GeometricBenchmark.v

  WHAT THE ROCQ FILE PROVES. A parser `RawTask → option Task`, a seven-element transform AST,
  `demo_to_transform` (first matching transform, `TF_Identity` as fallback), and the solver
  `kleisli_full`: look the test up among the demo inputs, otherwise apply the transform
  detected from the FIRST demo. Eight tasks G1–G8 are checked by `reflexivity`.

  HERE.
  * The eight tasks, re-checked by evaluation (`tasks_correct`). G8 is answered by lookup
    (the test is the demo input), the others by detection.
  * Detection is sound and complete for the seven transforms (`demoToTransform_spec`).
  * Parsing inverts serialisation (`parseGrid_serialize`) and rejects colours `≥ 10`.
  * The header is wrong in three places, each refuted by evaluation:
    - "TF_AntiTranspose … 8 elements; all detected": the AST has 7 constructors and the
      anti-transpose is not detected (`antiTranspose_not_detected`);
    - "the 6 detected transforms + identity = 7 elements of D₄ … form a subgroup": they
      are not closed under composition (`seven_not_closed`), as no 7-element subset of a
      group of order 8 can be;
    - G5 "consensus on 2 demos": only the first demo is read (`first_demo_only`).
  * A symmetric demo makes detection pick a different transform from the one intended
    (`detection_ambiguous`).
-/
import TDLean.ARC.Grid
import TDLean.ARC.Geometry
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.ARC.GeometryBench

open TDLean.ARC TDLean.ARC.Geometry

/-! ## Parser -/

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : parse_row -/
def parseRow : List Nat → Option (List Color10)
  | [] => some []
  | x :: xs => match natToColor x, parseRow xs with
    | some c, some cs => some (c :: cs)
    | _, _ => none

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : parse_grid -/
def parseGrid : Grid → Option CGrid
  | [] => some []
  | r :: rs => match parseRow r, parseGrid rs with
    | some cr, some crs => some (cr :: crs)
    | _, _ => none

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v -- auxiliary to this port -/
theorem natToColor_toNat (c : Color10) : natToColor c.toNat = some c := by cases c <;> rfl

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v -- auxiliary to this port -/
theorem parseRow_serialize (r : List Color10) : parseRow (r.map Color10.toNat) = some r := by
  induction r with
  | nil => rfl
  | cons c cs ih => simp [parseRow, natToColor_toNat, ih]

/-- Parsing inverts serialisation.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : parse_grid, serialize_grid -/
theorem parseGrid_serialize (g : CGrid) : parseGrid (serializeGrid g) = some g := by
  induction g with
  | nil => rfl
  | cons r rs ih =>
      simp only [serializeGrid, List.map_cons] at *
      simp [parseGrid, parseRow_serialize, ih]

/-- Out-of-range colours are rejected. ORACLE: arc-agi/ARC2_GeometricBenchmark.v : parse_row -/
theorem parseGrid_ten : parseGrid [[10]] = none := rfl

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : RawTask -/
structure RawTask where
  train : List (Grid × Grid)
  test : List Grid

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : parse_demos -/
def parseDemos : List (Grid × Grid) → Option (List Demo)
  | [] => some []
  | (a, b) :: rs => match parseGrid a, parseGrid b, parseDemos rs with
    | some x, some y, some ds => some ((x, y) :: ds)
    | _, _, _ => none

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : parse_tests -/
def parseTests : List Grid → Option (List CGrid)
  | [] => some []
  | t :: ts => match parseGrid t, parseTests ts with
    | some x, some xs => some (x :: xs)
    | _, _ => none

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : parse_task -/
def parseTask (rt : RawTask) : Option Task :=
  match parseDemos rt.train, parseTests rt.test with
  | some ds, some ts => some ⟨ds, ts⟩
  | _, _ => none

/-! ## Transforms and detection -/

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : Transform -/
inductive Transform
  | identity | flipH | flipV | rotate90 | rotate180 | rotate270 | transpose
  deriving DecidableEq, Repr, Fintype
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Transform :=
  ⟨Transform.enumList, fun x => List.mem_of_getElem? (Transform.enumList_getElem?_ctorIdx_eq x)⟩

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : eval -/
def eval : Transform → Grid → Grid
  | .identity => id
  | .flipH => ARC.flipH
  | .flipV => ARC.flipV
  | .rotate90 => ARC.rotate90
  | .rotate180 => ARC.rotate180
  | .rotate270 => ARC.rotate270
  | .transpose => ARC.transpose

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : demo_to_transform -/
def demoToTransform (gi go : Grid) : Transform :=
  if gridEqb gi go then .identity
  else if gridEqb go (ARC.flipH gi) then .flipH
  else if gridEqb go (ARC.flipV gi) then .flipV
  else if gridEqb go (ARC.rotate180 gi) then .rotate180
  else if gridEqb go (ARC.transpose gi) then .transpose
  else if gridEqb go (ARC.rotate90 gi) then .rotate90
  else if gridEqb go (ARC.rotate270 gi) then .rotate270
  else .identity

/-- Detection reproduces the demo iff some one of the seven transforms does.
  Rocq checks six instances (`taskG*_detects_*`).
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : taskG1_detects_flip_h, taskG4_detects_transpose -/
theorem demoToTransform_spec (gi go : Grid) :
    eval (demoToTransform gi go) gi = go ↔
      go ∈ [gi, ARC.flipH gi, ARC.flipV gi, ARC.rotate180 gi, ARC.transpose gi,
        ARC.rotate90 gi, ARC.rotate270 gi] := by
  unfold demoToTransform
  simp only [gridEqb_eq_decide]
  split_ifs <;> simp_all [eval, eq_comm]

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : demos_first_transform -/
def demosFirstTransform : List NatDemo → Transform
  | [] => .identity
  | (gi, go) :: _ => demoToTransform gi go

/-- Only the first demo is read: the "consensus on 2 demos" of task G5 does not exist.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : demos_first_transform, taskG5_correct -/
theorem first_demo_only (d : NatDemo) (ds : List NatDemo) :
    demosFirstTransform (d :: ds) = demosFirstTransform [d] := rfl

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : kleisli_full -/
def kleisliFull (demos : List NatDemo) (test : Grid) : Grid :=
  match demoLookup demos test with
  | some go => go
  | none => eval (demosFirstTransform demos) test

/-- A demo input is answered by lookup.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : taskG8_correct -/
theorem kleisliFull_demo (gi go : Grid) (ds : List NatDemo) :
    kleisliFull ((gi, go) :: ds) gi = go := by
  simp [kleisliFull, demoLookup, gridEqb_refl]

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : kleisli_color_full -/
def kleisliColorFull : Solver := bindSolver kleisliFull

/-- ORACLE: arc-agi/ARC2_GeometricBenchmark.v : solve_raw_task -/
def solveRawTask (rt : RawTask) : List CGrid :=
  match parseTask rt with
  | some t => runTask kleisliColorFull t
  | none => []

/-! ## The eight tasks -/

open Color10 in
/-- The eight tasks and their expected outputs.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : taskG1_raw, taskG2_raw, taskG3_raw, taskG4_raw,
  taskG5_raw, taskG6_raw, taskG7_raw, taskG8_raw -/
def tasks : List (RawTask × List CGrid) :=
  [ (⟨[([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])], [[[7, 8, 9], [1, 1, 1]]]⟩,
      [[[C9, C8, C7], [C1, C1, C1]]]),
    (⟨[([[1, 2], [3, 4], [5, 6]], [[5, 6], [3, 4], [1, 2]])], [[[7, 8], [9, 1]]]⟩,
      [[[C9, C1], [C7, C8]]]),
    (⟨[([[1, 2, 3], [4, 5, 6]], [[6, 5, 4], [3, 2, 1]])], [[[7, 8, 9], [1, 2, 3]]]⟩,
      [[[C3, C2, C1], [C9, C8, C7]]]),
    (⟨[([[1, 2, 3], [4, 5, 6]], [[1, 4], [2, 5], [3, 6]])], [[[7, 8], [9, 1]]]⟩,
      [[[C7, C9], [C8, C1]]]),
    (⟨[([[1, 2]], [[2, 1]]), ([[3, 4, 5]], [[5, 4, 3]])], [[[6, 7, 8, 9]]]⟩,
      [[[C9, C8, C7, C6]]]),
    (⟨[([[1, 2, 3], [4, 5, 6]], [[4, 1], [5, 2], [6, 3]])], [[[7, 8], [9, 1]]]⟩,
      [[[C9, C7], [C1, C8]]]),
    (⟨[([[1, 2, 3], [4, 5, 6]], [[3, 6], [2, 5], [1, 4]])], [[[7, 8], [9, 1]]]⟩,
      [[[C8, C1], [C7, C9]]]),
    (⟨[([[1, 2, 3], [4, 5, 6]], [[3, 2, 1], [6, 5, 4]])], [[[1, 2, 3], [4, 5, 6]]]⟩,
      [[[C3, C2, C1], [C6, C5, C4]]]) ]

/-- All eight tasks parse and are solved, by evaluation.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : GEOMETRIC_BENCHMARK_OK, all_parse, taskG1_correct,
  taskG2_correct, taskG3_correct, taskG4_correct, taskG5_correct, taskG6_correct,
  taskG7_correct, taskG8_correct -/
theorem tasks_correct :
    tasks.all (fun p => (parseTask p.1).isSome && solveRawTask p.1 == p.2) = true := by
  decide

/-- Rocq's six detection checks.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : taskG1_detects_flip_h, taskG2_detects_flip_v,
  taskG3_detects_rotate_180, taskG4_detects_transpose, taskG6_detects_rotate_90,
  taskG7_detects_rotate_270 -/
theorem detects :
    demoToTransform [[1, 2, 3], [4, 5, 6]] [[3, 2, 1], [6, 5, 4]] = .flipH ∧
    demoToTransform [[1, 2], [3, 4], [5, 6]] [[5, 6], [3, 4], [1, 2]] = .flipV ∧
    demoToTransform [[1, 2, 3], [4, 5, 6]] [[6, 5, 4], [3, 2, 1]] = .rotate180 ∧
    demoToTransform [[1, 2, 3], [4, 5, 6]] [[1, 4], [2, 5], [3, 6]] = .transpose ∧
    demoToTransform [[1, 2, 3], [4, 5, 6]] [[4, 1], [5, 2], [6, 3]] = .rotate90 ∧
    demoToTransform [[1, 2, 3], [4, 5, 6]] [[3, 6], [2, 5], [1, 4]] = .rotate270 := by
  decide

/-! ## Corrections to the header -/

/-- The anti-transpose is a D₄ element that `demo_to_transform` does not detect: the
  fallback answer does not reproduce the demo.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : demo_to_transform, Transform -/
theorem antiTranspose_not_detected :
    eval (demoToTransform [[1, 2], [3, 4]] (antiTranspose [[1, 2], [3, 4]])) [[1, 2], [3, 4]] ≠
      antiTranspose [[1, 2], [3, 4]] := by
  decide

/-- The identity and the six detected transforms are not closed under composition:
  `rotate_180 ∘ transpose` is none of them.
  ORACLE: arc-agi/ARC2_GeometricBenchmark.v : Transform, eval -/
theorem seven_not_closed :
    ∀ t : Transform, eval t [[1, 2], [3, 4]] ≠ ARC.rotate180 (ARC.transpose [[1, 2], [3, 4]]) := by
  decide

/-- A symmetric demo: the intended vertical flip is detected as a horizontal flip, and the
  two disagree on a new test. ORACLE: arc-agi/ARC2_GeometricBenchmark.v : demo_to_transform -/
theorem detection_ambiguous :
    ARC.flipV [[1, 2], [2, 1]] = [[2, 1], [1, 2]] ∧
    demoToTransform [[1, 2], [2, 1]] [[2, 1], [1, 2]] = .flipH ∧
    ARC.flipH [[1, 2], [3, 4]] ≠ ARC.flipV [[1, 2], [3, 4]] := by
  decide

end TDLean.ARC.GeometryBench
