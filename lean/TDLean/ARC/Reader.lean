/-
  TDLean.ARC.Reader -- `arc-agi/ARC2_TaskReader.v`: the task reader is a bijection between
  `Color10` grids and `nat` grids with entries `< 10`, and it validates nothing else.

  ORACLE: arc-agi/ARC2_TaskReader.v

  WHAT THE ROCQ FILE PROVES. `parse_row`/`parse_grid`/`parse_task` turn `nat` lists into
  `Color10` lists, failing on any entry `≥ 10`; the soundness, completeness, length and
  round-trip lemmas are all correct. There is no text or JSON parsing: the "raw JSON-like
  task" is already a Rocq record of `nat` lists.

  WHAT IS OVERSTATED.
  * Banner step (2), "VALIDATES the parsed grid against the 10-color CFG by proving it derives
    from NT_ColorGrid": `grid_derives_check` is `fun _ => true`, and the file proves that it
    is always `true`. No grammar is consulted.
  * Banner item 10 ("the seven-symbol invariant holds at the task level") is never stated.
  * The reader accepts ragged and empty grids (`parse_accepts_ragged`): ARC grids are
    rectangular with 1–30 rows and columns, and nothing checks this.

  HERE. `parseGrid_eq_some_iff` (parsing is exactly the inverse of serialisation, one
  statement for Rocq's eight round-trip and length lemmas), `parseGrid_isSome_iff`
  (success iff all entries `< 10`), the task-level version, and the worked example by
  evaluation.
-/
import TDLean.ARC.Grid

namespace TDLean.ARC.Reader

open TDLean.ARC

/-- ORACLE: arc-agi/ARC2_TaskReader.v : nat_to_color_sound, color_nat_round_trip -/
theorem natToColor_eq_some (n : Nat) (c : Color10) : natToColor n = some c ↔ c.toNat = n := by
  rcases n with _|_|_|_|_|_|_|_|_|_|n
  all_goals first | (cases c <;> decide) | skip
  have hn : natToColor (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = none := rfl
  rw [hn]
  exact ⟨fun h => (nomatch h), fun h => False.elim (by have := toNat_lt c; omega)⟩

/-- ORACLE: arc-agi/ARC2_TaskReader.v : nat_to_color_in_range, nat_to_color_out_of_range,
  is_color_nat_iff -/
theorem natToColor_isSome (n : Nat) : (natToColor n).isSome ↔ n < 10 := by
  rcases n with _|_|_|_|_|_|_|_|_|_|n
  all_goals first | decide | skip
  have hn : natToColor (n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = none := rfl
  rw [hn]
  exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (by omega)⟩

/-- ORACLE: arc-agi/ARC2_TaskReader.v : parse_row -/
def parseRow : List Nat → Option (List Color10)
  | [] => some []
  | x :: rest =>
      match natToColor x, parseRow rest with
      | some c, some cs => some (c :: cs)
      | _, _ => none

/-- ORACLE: arc-agi/ARC2_TaskReader.v : parse_grid -/
def parseGrid : List (List Nat) → Option CGrid
  | [] => some []
  | r :: rest =>
      match parseRow r, parseGrid rest with
      | some cr, some crest => some (cr :: crest)
      | _, _ => none

/-- `parse_row` inverts `serialize_row`, exactly.
  ORACLE: arc-agi/ARC2_TaskReader.v : serialize_parse_row, parse_serialize_row,
  parse_row_length, parse_row_empty -/
theorem parseRow_eq_some_iff (xs : List Nat) (cs : List Color10) :
    parseRow xs = some cs ↔ cs.map Color10.toNat = xs := by
  induction xs generalizing cs with
  | nil => cases cs <;> simp [parseRow]
  | cons x xs ih =>
      cases cs with
      | nil =>
          simp only [parseRow, List.map_nil, reduceCtorEq, iff_false]
          cases natToColor x <;> cases parseRow xs <;> simp
      | cons c cs =>
          simp only [List.map_cons, List.cons.injEq, ← ih, ← natToColor_eq_some, parseRow]
          cases natToColor x <;> cases parseRow xs <;> simp

/-- **The reader is exactly the inverse of serialisation.**
  ORACLE: arc-agi/ARC2_TaskReader.v : serialize_parse_grid, parse_serialize_grid,
  parse_grid_length, parse_grid_row_lengths, parse_grid_empty -/
theorem parseGrid_eq_some_iff (rows : List (List Nat)) (g : CGrid) :
    parseGrid rows = some g ↔ serializeGrid g = rows := by
  induction rows generalizing g with
  | nil => cases g <;> simp [parseGrid, serializeGrid]
  | cons r rows ih =>
      cases g with
      | nil =>
          simp only [parseGrid, serializeGrid, List.map_nil, reduceCtorEq, iff_false]
          cases parseRow r <;> cases parseGrid rows <;> simp
      | cons cr g =>
          have ih' := ih g
          simp only [serializeGrid] at ih'
          simp only [serializeGrid, List.map_cons, List.cons.injEq, ← ih',
            ← parseRow_eq_some_iff, parseGrid]
          cases parseRow r <;> cases parseGrid rows <;> simp

/-- Parsing succeeds iff every entry is `< 10`.
  ORACLE: arc-agi/ARC2_TaskReader.v : parse_grid_all_valid, parse_row_all_valid,
  parse_row_some, parse_row_none_means_bad, parse_row_singleton -/
theorem parseGrid_isSome_iff (rows : List (List Nat)) :
    (parseGrid rows).isSome ↔ ∀ r ∈ rows, ∀ x ∈ r, x < 10 := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨g, hg⟩
    rw [← (parseGrid_eq_some_iff _ _).1 hg]
    exact (serialize_deserialize_iff _).1 (by rw [deserialize_serialize])
  · intro h
    exact ⟨deserializeGrid rows, (parseGrid_eq_some_iff _ _).2 ((serialize_deserialize_iff _).2 h)⟩

/-- The reader accepts ragged and empty grids: no rectangularity or size check.
  ORACLE: arc-agi/ARC2_TaskReader.v : parse_grid, raw_grid_valid -/
theorem parse_accepts_ragged :
    parseGrid [[1, 2], [3]] = some [[.C1, .C2], [.C3]] ∧ parseGrid [] = some [] ∧
      parseGrid [[]] = some [[]] := by
  decide

/-- ORACLE: arc-agi/ARC2_TaskReader.v : RawDemo -/
abbrev RawDemo := List (List Nat) × List (List Nat)

/-- ORACLE: arc-agi/ARC2_TaskReader.v : RawTask -/
structure RawTask where
  train : List RawDemo
  test : List (List (List Nat))

/-- ORACLE: arc-agi/ARC2_TaskReader.v : parse_demo -/
def parseDemo (rd : RawDemo) : Option Demo :=
  match parseGrid rd.1, parseGrid rd.2 with
  | some gi, some go => some (gi, go)
  | _, _ => none

/-- ORACLE: arc-agi/ARC2_TaskReader.v : parse_demos -/
def parseDemos : List RawDemo → Option (List Demo)
  | [] => some []
  | rd :: rs =>
      match parseDemo rd, parseDemos rs with
      | some d, some ds => some (d :: ds)
      | _, _ => none

/-- ORACLE: arc-agi/ARC2_TaskReader.v : parse_tests -/
def parseTests : List (List (List Nat)) → Option (List CGrid)
  | [] => some []
  | rt :: rs =>
      match parseGrid rt, parseTests rs with
      | some t, some ts => some (t :: ts)
      | _, _ => none

/-- ORACLE: arc-agi/ARC2_TaskReader.v : parse_task -/
def parseTask (rt : RawTask) : Option Task :=
  match parseDemos rt.train, parseTests rt.test with
  | some ds, some ts => some ⟨ds, ts⟩
  | _, _ => none

/-- Entries `< 10`. ORACLE: arc-agi/ARC2_TaskReader.v : raw_grid_valid -/
def Valid (g : List (List Nat)) : Prop := ∀ r ∈ g, ∀ x ∈ r, x < 10

/-- ORACLE: arc-agi/ARC2_TaskReader.v : raw_task_valid, raw_demo_valid -/
def TaskValid (rt : RawTask) : Prop :=
  (∀ d ∈ rt.train, Valid d.1 ∧ Valid d.2) ∧ ∀ g ∈ rt.test, Valid g

/-- ORACLE: arc-agi/ARC2_TaskReader.v -- auxiliary to this port -/
theorem parseDemos_isSome_iff : ∀ rds : List RawDemo,
    (parseDemos rds).isSome ↔ ∀ d ∈ rds, Valid d.1 ∧ Valid d.2
  | [] => by simp [parseDemos]
  | rd :: rs => by
      have ih := parseDemos_isSome_iff rs
      have h1 := parseGrid_isSome_iff rd.1
      have h2 := parseGrid_isSome_iff rd.2
      simp only [parseDemos, parseDemo, List.mem_cons, forall_eq_or_imp, Valid] at ih h1 h2 ⊢
      rw [← ih, ← h1, ← h2]
      cases parseGrid rd.1 <;> cases parseGrid rd.2 <;> cases parseDemos rs <;> simp

/-- ORACLE: arc-agi/ARC2_TaskReader.v -- auxiliary to this port -/
theorem parseTests_isSome_iff : ∀ rts : List (List (List Nat)),
    (parseTests rts).isSome ↔ ∀ g ∈ rts, Valid g
  | [] => by simp [parseTests]
  | rt :: rs => by
      have ih := parseTests_isSome_iff rs
      have h1 := parseGrid_isSome_iff rt
      simp only [parseTests, List.mem_cons, forall_eq_or_imp, Valid] at ih h1 ⊢
      rw [← ih, ← h1]
      cases parseGrid rt <;> cases parseTests rs <;> simp

/-- A raw task parses iff it is valid (Rocq: the `→` direction).
  ORACLE: arc-agi/ARC2_TaskReader.v : valid_task_parses, valid_demos_parse, valid_tests_parse,
  valid_demo_parses -/
theorem parseTask_isSome_iff (rt : RawTask) : (parseTask rt).isSome ↔ TaskValid rt := by
  rw [TaskValid, ← parseDemos_isSome_iff, ← parseTests_isSome_iff, parseTask]
  cases parseDemos rt.train <;> cases parseTests rt.test <;> simp

/-- ORACLE: arc-agi/ARC2_TaskReader.v -- auxiliary to this port -/
theorem parseTests_length : ∀ (rts : List (List (List Nat))) (ts : List CGrid),
    parseTests rts = some ts → ts.length = rts.length
  | [], ts, h => by simp [parseTests] at h; simp [← h]
  | rt :: rs, ts, h => by
      simp only [parseTests] at h
      cases h1 : parseGrid rt <;> cases h2 : parseTests rs <;> simp [h1, h2] at h
      subst h
      simp [parseTests_length rs _ h2]

/-- Valid tasks parse and run, one output per test input.
  ORACLE: arc-agi/ARC2_TaskReader.v : parse_then_run_total, run_task_length -/
theorem parse_then_run (solve : Solver) (rt : RawTask) (h : TaskValid rt) :
    ∃ t, parseTask rt = some t ∧ (runTask solve t).length = rt.test.length := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 ((parseTask_isSome_iff rt).2 h)
  refine ⟨t, ht, ?_⟩
  simp only [parseTask] at ht
  cases h1 : parseDemos rt.train <;> cases h2 : parseTests rt.test <;> simp [h1, h2] at ht
  subst ht
  simp [runTask, parseTests_length _ _ h2]

/-- ORACLE: arc-agi/ARC2_TaskReader.v : example_raw_task -/
def exampleRawTask : RawTask := ⟨[([[1, 2], [3, 4]], [[2, 1], [4, 3]])], [[[5, 6], [7, 8]]]⟩

/-- The worked example parses, and the identity solver returns the test input.
  ORACLE: arc-agi/ARC2_TaskReader.v : example_raw_task_valid, example_parses,
  example_run_identity, run_task_identity, identity_solver_returns_input -/
theorem example_run :
    (parseTask exampleRawTask).map (runTask fun _ g => g) =
      some [[[.C5, .C6], [.C7, .C8]]] := by
  decide

end TDLean.ARC.Reader
