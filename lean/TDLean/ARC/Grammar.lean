/-
  TDLean.ARC.Grammar -- the three "ARC as a grammar" files: a context-free grammar over cell
  terminals, the same grammar over the ten ARC colours, and a transform AST with its
  evaluation into grid endomaps.

  ORACLE: arc-agi/ARC2_Grammar.v, arc-agi/ARC2_ColorGrammar.v, arc-agi/ARC2_ComposeGrammar.v

  WHAT THE ROCQ FILES PROVE.
  * `ARC2_Grammar.v` ("A FAITHFUL CFG ENCODING", "Every ARC2 task is a CFG derivation"):
    productions `Start → Task → Grid Transform Grid`, `Grid → ε | Row Grid`,
    `Row → ε | cell Row`, eleven transform "markers" that are the cells `1..11`, and
    `Transform → Transform Transform | ε`. It proves that every grid's flattening derives from
    `Grid`, and that `encode_task g_in m g_out` (the flattened input, one marker cell, the
    flattened output) derives from `Start` when the marker derives from `Transform`.
    The grammar constrains nothing: every word of cell terminals is in `L(Start)`
    (`language_start_iff`), the marker hypothesis of `task_derives` is unnecessary
    (`encode_task_in_language_any`), and `encode_task` forgets row boundaries and where the
    marker sits, so it is not injective (`encode_task_not_injective`). Nothing about a
    task's transform can be read off a derivation.
  * `ARC2_ColorGrammar.v`: the same `Grid/Row/Cell` grammar over ten colour terminals and a
    phase table `1 + 3 + 3 + 3 = 10`. Its language is again every colour string
    (`color_language_iff`). `recolor_grid_still_derives` holds for every map `σ` (phase
    preserving or not), because every grid derives.
  * `ARC2_ComposeGrammar.v`: `eval : Transform → (Grid → Grid)` sends composition to
    composition (the identity/associativity laws, `normalize_preserves`). Four of its eleven
    "atomic" transforms (`keep_largest`, `keep_smallest`, `recolor_by_size`,
    `fill_background`) are defined as the identity ("placeholder"), so its twelve-way
    `eval_atomic_classification` names five copies of one function (`placeholders_collapse`);
    `count_to_color` returns the number of ROWS (`count_to_color_counts_rows`).

  HERE. Every Rocq theorem of the three files is ported (the record-of-laws
  `FunctorData` as a conjunction); the three statements above are added.
-/
import TDLean.ARC.Grid
import Mathlib.Data.Fintype.Card

namespace TDLean.ARC.Grammar

/-! ## `ARC2_Grammar.v` -- the cell grammar -/

/-- ORACLE: arc-agi/ARC2_Grammar.v : Terminal -/
inductive Terminal
  | cell : Nat → Terminal
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_Grammar.v : NonTerminal -/
inductive NonTerminal
  | start | grid | row | component | object | transform | task
  deriving DecidableEq, Repr, Fintype

/-- ORACLE: arc-agi/ARC2_Grammar.v : seven_nonterminals, nonterminal_count, num_nonterminals -/
theorem nonterminal_count : Fintype.card NonTerminal = 7 := rfl

/-- ORACLE: arc-agi/ARC2_Grammar.v : Symbol -/
inductive Symbol
  | t : Terminal → Symbol
  | nt : NonTerminal → Symbol
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_Grammar.v : Sentential -/
abbrev Sentential := List Symbol

/-- ORACLE: arc-agi/ARC2_Grammar.v : row_to_sentential -/
def rowToSentential (r : List Nat) : Sentential := r.map (fun c => .t (.cell c))

/-- The productions (P1–P10; the eleven atomic transforms are the marker cells `1..11`).
  ORACLE: arc-agi/ARC2_Grammar.v : deriv -/
inductive Deriv : NonTerminal → Sentential → Prop
  | startTask : Deriv .start [.nt .task]
  | task : Deriv .task [.nt .grid, .nt .transform, .nt .grid]
  | gridEmpty : Deriv .grid []
  | gridCons : Deriv .grid [.nt .row, .nt .grid]
  | rowEmpty : Deriv .row []
  | rowCons (c : Nat) : Deriv .row [.t (.cell c), .nt .row]
  | componentIsObject : Deriv .component [.nt .object]
  | objectSingleton (c : Nat) : Deriv .object [.t (.cell c)]
  | objectCons (c : Nat) : Deriv .object [.t (.cell c), .nt .object]
  | transformIdentity : Deriv .transform []
  | transformMarker (m : Nat) : 1 ≤ m → m ≤ 11 → Deriv .transform [.t (.cell m)]
  | transformCompose : Deriv .transform [.nt .transform, .nt .transform]

/-- ORACLE: arc-agi/ARC2_Grammar.v : step -/
inductive Step : Sentential → Sentential → Prop
  | here {nt : NonTerminal} {rhs after : Sentential} :
      Deriv nt rhs → Step (.nt nt :: after) (rhs ++ after)
  | skip {s : Symbol} {rest rest' : Sentential} : Step rest rest' → Step (s :: rest) (s :: rest')

/-- ORACLE: arc-agi/ARC2_Grammar.v : steps -/
inductive Steps : Sentential → Sentential → Prop
  | refl (s : Sentential) : Steps s s
  | step {s1 s2 s3 : Sentential} : Step s1 s2 → Steps s2 s3 → Steps s1 s3

/-- ORACLE: arc-agi/ARC2_Grammar.v : derives_to -/
def DerivesTo (nt : NonTerminal) (w : Sentential) : Prop := Steps [.nt nt] w

/-- ORACLE: arc-agi/ARC2_Grammar.v : is_terminal -/
def isTerminal : Symbol → Bool
  | .t _ => true
  | .nt _ => false

/-- ORACLE: arc-agi/ARC2_Grammar.v : all_terminals -/
def allTerminals (s : Sentential) : Bool := s.all isTerminal

/-- ORACLE: arc-agi/ARC2_Grammar.v : language -/
def Language (nt : NonTerminal) (w : Sentential) : Prop := DerivesTo nt w ∧ allTerminals w = true

/-- ORACLE: arc-agi/ARC2_Grammar.v : steps_trans -/
theorem steps_trans {s1 s2 s3 : Sentential} (h12 : Steps s1 s2) (h23 : Steps s2 s3) :
    Steps s1 s3 := by
  induction h12 with
  | refl => exact h23
  | step h _ ih => exact .step h (ih h23)

/-- ORACLE: arc-agi/ARC2_Grammar.v : steps_one -/
theorem steps_one {s s' : Sentential} (h : Step s s') : Steps s s' := .step h (.refl _)

/-- ORACLE: arc-agi/ARC2_Grammar.v : steps_cons_skip -/
theorem steps_cons {s s' : Sentential} (x : Symbol) (h : Steps s s') :
    Steps (x :: s) (x :: s') := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (.skip h) ih

/-- ORACLE: arc-agi/ARC2_Grammar.v : steps_prefix_skip -/
theorem steps_prefix (pre : Sentential) {s s' : Sentential} (h : Steps s s') :
    Steps (pre ++ s) (pre ++ s') := by
  induction pre with
  | nil => exact h
  | cons x xs ih => exact steps_cons x ih

/-- ORACLE: arc-agi/ARC2_Grammar.v : step_append_suffix -/
theorem step_suffix {s1 s2 : Sentential} (suf : Sentential) (h : Step s1 s2) :
    Step (s1 ++ suf) (s2 ++ suf) := by
  induction h with
  | here d => rw [List.cons_append, List.append_assoc]; exact .here d
  | skip _ ih => exact .skip ih

/-- ORACLE: arc-agi/ARC2_Grammar.v : steps_suffix -/
theorem steps_suffix {s s' : Sentential} (suf : Sentential) (h : Steps s s') :
    Steps (s ++ suf) (s' ++ suf) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (step_suffix suf h) ih

/-- ORACLE: arc-agi/ARC2_Grammar.v : row_derives -/
theorem row_derives (r : List Nat) : DerivesTo .row (rowToSentential r) := by
  induction r with
  | nil => exact steps_one (by simpa using (Step.here (after := []) Deriv.rowEmpty))
  | cons c rest ih =>
      refine .step (Step.here (after := []) (Deriv.rowCons c)) ?_
      simpa [rowToSentential] using steps_cons (.t (.cell c)) ih

/-- ORACLE: arc-agi/ARC2_Grammar.v : flatten_grid -/
def flattenGrid (g : Grid) : Sentential := (g.map rowToSentential).flatten

/-- ORACLE: arc-agi/ARC2_Grammar.v : grid_derives -/
theorem grid_derives (g : Grid) : DerivesTo .grid (flattenGrid g) := by
  induction g with
  | nil => exact steps_one (by simpa using (Step.here (after := []) Deriv.gridEmpty))
  | cons r rest ih =>
      refine .step (Step.here (after := []) Deriv.gridCons) ?_
      have h1 := steps_suffix [.nt .grid] (row_derives r)
      have h2 := steps_prefix (rowToSentential r) ih
      simpa [flattenGrid] using steps_trans h1 h2

/-- ORACLE: arc-agi/ARC2_Grammar.v : encode_task -/
def encodeTask (gIn : Grid) (m : Nat) (gOut : Grid) : Sentential :=
  flattenGrid gIn ++ .t (.cell m) :: flattenGrid gOut

/-- ORACLE: arc-agi/ARC2_Grammar.v : flip_h_marker_derives, flip_v_marker_derives,
  rotate_90_marker_derives, identity_transform_derives -/
theorem marker_derives {m : Nat} (h1 : 1 ≤ m) (h2 : m ≤ 11) :
    DerivesTo .transform [.t (.cell m)] :=
  steps_one (by simpa using (Step.here (after := []) (Deriv.transformMarker m h1 h2)))

/-- ORACLE: arc-agi/ARC2_Grammar.v -- auxiliary to this port -/
theorem identity_transform_derives : DerivesTo .transform [] :=
  steps_one (by simpa using (Step.here (after := []) Deriv.transformIdentity))

/-- Task derivation, with the marker's derivation as hypothesis (as in Rocq).
  ORACLE: arc-agi/ARC2_Grammar.v : task_derives, encode_task_in_language -/
theorem task_derives (gIn gOut : Grid) (m : Nat) (hm : DerivesTo .transform [.t (.cell m)]) :
    DerivesTo .start (encodeTask gIn m gOut) := by
  refine .step (Step.here (after := []) Deriv.startTask) ?_
  refine .step (Step.here (after := []) Deriv.task) ?_
  have a := steps_suffix [.nt .transform, .nt .grid] (grid_derives gIn)
  have b := steps_prefix (flattenGrid gIn) (steps_suffix [.nt .grid] hm)
  have c := steps_prefix (flattenGrid gIn ++ [.t (.cell m)]) (grid_derives gOut)
  have := steps_trans a (steps_trans (by simpa using b) c)
  simpa [encodeTask] using this

/-- ORACLE: arc-agi/ARC2_Grammar.v -- auxiliary to this port -/
theorem allTerminals_flatten (g : Grid) : allTerminals (flattenGrid g) = true := by
  simp [allTerminals, flattenGrid, rowToSentential, isTerminal]

/-- ORACLE: arc-agi/ARC2_Grammar.v : encode_task_terminals, flatten_grid_terminals,
  row_to_sentential_terminals -/
theorem encode_task_terminals (gIn : Grid) (m : Nat) (gOut : Grid) :
    allTerminals (encodeTask gIn m gOut) = true := by
  simp [allTerminals, encodeTask, flattenGrid, rowToSentential, isTerminal]

/-- ORACLE: arc-agi/ARC2_Grammar.v -- auxiliary to this port -/
theorem terminal_word {w : Sentential} (h : allTerminals w = true) :
    ∃ r : List Nat, w = rowToSentential r := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
      simp only [allTerminals, List.all_cons, Bool.and_eq_true] at h
      obtain ⟨r, rfl⟩ := ih h.2
      cases x with
      | t a => cases a with | cell c => exact ⟨c :: r, rfl⟩
      | nt _ => simp [isTerminal] at h

/-- `L(Start)` is EVERY word of cell terminals: the grammar accepts everything, so a
  derivation carries no information about a task. Absent in Rocq.
  ORACLE: arc-agi/ARC2_Grammar.v : language, encode_task_in_L_Start, ARC_GRAMMAR_OK -/
theorem language_start_iff (w : Sentential) : Language .start w ↔ allTerminals w = true := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨r, rfl⟩ := terminal_word h
  refine .step (Step.here (after := []) Deriv.startTask) ?_
  refine .step (Step.here (after := []) Deriv.task) ?_
  have a := steps_suffix [.nt .transform, .nt .grid] (grid_derives [r])
  have b := steps_prefix (flattenGrid [r]) (steps_suffix [.nt .grid] identity_transform_derives)
  have c := steps_prefix (flattenGrid [r])
    (steps_one (by simpa using (Step.here (after := []) Deriv.gridEmpty)))
  have := steps_trans a (steps_trans (by simpa using b) c)
  simpa [flattenGrid] using this

/-- The marker hypothesis of `task_derives` is unnecessary: every encoding is in `L(Start)`,
  for every marker `m`, including the non-markers `0` and `≥ 12`.
  ORACLE: arc-agi/ARC2_Grammar.v : task_derives, encode_task_in_L_Start -/
theorem encode_task_in_language_any (gIn : Grid) (m : Nat) (gOut : Grid) :
    Language .start (encodeTask gIn m gOut) :=
  (language_start_iff _).2 (encode_task_terminals _ _ _)

/-- The encoding is not faithful: it forgets row boundaries and where the marker is.
  ORACLE: arc-agi/ARC2_Grammar.v : encode_task, flatten_grid -/
theorem encode_task_not_injective :
    encodeTask [[1]] 2 [] = encodeTask [] 1 [[2]] ∧
      (([[1]], 2, []) : Grid × Nat × Grid) ≠ ([], 1, [[2]]) ∧
      flattenGrid [[1], [2]] = flattenGrid [[1, 2]] ∧ flattenGrid [[]] = flattenGrid [] := by
  refine ⟨rfl, by decide, rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_Grammar.v : Axis, nt_axis, axis_count_sum, nt_axis_total -/
def ntAxis : NonTerminal → Fin 3
  | .start | .task => 1
  | .grid | .row => 0
  | .component | .object | .transform => 2

/-- The `2 + 2 + 3 = 7` axis count, computed from `nt_axis` (Rocq uses literals).
  ORACLE: arc-agi/ARC2_Grammar.v : count_on_axis, axis_count_sum -/
theorem axis_counts :
    (Finset.univ.filter (fun n => ntAxis n = 0)).card = 2 ∧
      (Finset.univ.filter (fun n => ntAxis n = 1)).card = 2 ∧
      (Finset.univ.filter (fun n => ntAxis n = 2)).card = 3 := by decide

/-! ## `ARC2_ColorGrammar.v` -- the ten-colour grammar -/

open TDLean.ARC (Color10)

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : all_colors -/
def allColors : List Color10 := [.C0, .C1, .C2, .C3, .C4, .C5, .C6, .C7, .C8, .C9]

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : all_colors_length, all_colors_complete -/
theorem allColors_spec : allColors.length = 10 ∧ (∀ c, c ∈ allColors) ∧ allColors.Nodup := by
  refine ⟨rfl, fun c => by cases c <;> decide, by decide⟩

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : Phase -/
inductive Phase
  | background | I | N | F
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : color_phase -/
def colorPhase : Color10 → Phase
  | .C0 => .background
  | .C1 | .C5 | .C8 => .I
  | .C2 | .C4 | .C6 => .N
  | .C3 | .C7 | .C9 => .F

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : count_phase -/
def countPhase (ph : Phase) : Nat := (allColors.filter (fun c => colorPhase c == ph)).length

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : phase_partition, phase_partition_sum,
  axes_sum_to_nine, total_colors, color_phase_total -/
theorem phase_partition :
    countPhase .background = 1 ∧ countPhase .I = 3 ∧ countPhase .N = 3 ∧ countPhase .F = 3 := by
  decide

/-- Terminals are the colours (Rocq's `ColorT` is a renaming of `Color10`, with
  `terminal_color_inverse`/`color_terminal_inverse`).
  ORACLE: arc-agi/ARC2_ColorGrammar.v : ColorNT, ColorT, Symb -/
inductive ColorNT
  | colorGrid | colorRow | cell
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : Symb, Sentence -/
inductive CSymb
  | nt : ColorNT → CSymb
  | t : Color10 → CSymb
  deriving DecidableEq, Repr

/-- Rocq's ten `step_cell_k` constructors are the one constructor `cell t`.
  ORACLE: arc-agi/ARC2_ColorGrammar.v : step -/
inductive CStep : List CSymb → List CSymb → Prop
  | cell (c : Color10) (pre post : List CSymb) :
      CStep (pre ++ [.nt .cell] ++ post) (pre ++ [.t c] ++ post)
  | rowEps (pre post : List CSymb) : CStep (pre ++ [.nt .colorRow] ++ post) (pre ++ post)
  | rowCons (pre post : List CSymb) :
      CStep (pre ++ [.nt .colorRow] ++ post) (pre ++ [.nt .cell, .nt .colorRow] ++ post)
  | gridEps (pre post : List CSymb) : CStep (pre ++ [.nt .colorGrid] ++ post) (pre ++ post)
  | gridCons (pre post : List CSymb) :
      CStep (pre ++ [.nt .colorGrid] ++ post) (pre ++ [.nt .colorRow, .nt .colorGrid] ++ post)

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : steps -/
inductive CSteps : List CSymb → List CSymb → Prop
  | refl (s : List CSymb) : CSteps s s
  | step {s1 s2 s3 : List CSymb} : CStep s1 s2 → CSteps s2 s3 → CSteps s1 s3

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : steps_concat -/
theorem csteps_trans {s1 s2 s3 : List CSymb} (h12 : CSteps s1 s2) (h23 : CSteps s2 s3) :
    CSteps s1 s3 := by
  induction h12 with
  | refl => exact h23
  | step h _ ih => exact .step h (ih h23)

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : step_left_context, step_right_context -/
theorem cstep_context {s1 s2 : List CSymb} (l r : List CSymb) (h : CStep s1 s2) :
    CStep (l ++ s1 ++ r) (l ++ s2 ++ r) := by
  cases h with
  | cell c pre post => simpa using CStep.cell c (l ++ pre) (post ++ r)
  | rowEps pre post => simpa using CStep.rowEps (l ++ pre) (post ++ r)
  | rowCons pre post => simpa using CStep.rowCons (l ++ pre) (post ++ r)
  | gridEps pre post => simpa using CStep.gridEps (l ++ pre) (post ++ r)
  | gridCons pre post => simpa using CStep.gridCons (l ++ pre) (post ++ r)

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : steps_left_context, steps_right_context -/
theorem csteps_context {s1 s2 : List CSymb} (l r : List CSymb) (h : CSteps s1 s2) :
    CSteps (l ++ s1 ++ r) (l ++ s2 ++ r) := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact .step (cstep_context l r h) ih

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v -- auxiliary to this port -/
theorem cstep_one {pre post : List CSymb} {a b : List CSymb} (h : CStep a b) :
    CSteps (pre ++ a ++ post) (pre ++ b ++ post) :=
  .step (cstep_context pre post h) (.refl _)

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : row_to_sentence -/
def rowToSentence (r : List Color10) : List CSymb := r.map CSymb.t

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : grid_to_sentence -/
def gridToSentence (g : List (List Color10)) : List CSymb := g.flatMap rowToSentence

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : cell_derives -/
theorem cell_derives (c : Color10) : CSteps [.nt .cell] [.t c] := by
  simpa using cstep_one (pre := []) (post := []) (CStep.cell c [] [])

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : row_derives, row_to_cells, cells_to_terminals,
  empty_row_derives -/
theorem crow_derives (r : List Color10) : CSteps [.nt .colorRow] (rowToSentence r) := by
  induction r with
  | nil => simpa using cstep_one (pre := []) (post := []) (CStep.rowEps [] [])
  | cons c rest ih =>
      have h1 : CSteps [.nt .colorRow] [.nt .cell, .nt .colorRow] := by
        simpa using cstep_one (pre := []) (post := []) (CStep.rowCons [] [])
      have h2 := csteps_context [] [.nt .colorRow] (cell_derives c)
      have h3 := csteps_context [.t c] [] ih
      simpa [rowToSentence] using
        csteps_trans h1 (csteps_trans (by simpa using h2) (by simpa using h3))

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : grid_derives, grid_to_rows, rows_to_sentences -/
theorem cgrid_derives (g : List (List Color10)) : CSteps [.nt .colorGrid] (gridToSentence g) := by
  induction g with
  | nil => simpa using cstep_one (pre := []) (post := []) (CStep.gridEps [] [])
  | cons r rest ih =>
      have h1 : CSteps [.nt .colorGrid] [.nt .colorRow, .nt .colorGrid] := by
        simpa using cstep_one (pre := []) (post := []) (CStep.gridCons [] [])
      have h2 := csteps_context [] [.nt .colorGrid] (crow_derives r)
      have h3 := csteps_context (rowToSentence r) [] ih
      simpa [gridToSentence] using
        csteps_trans h1 (csteps_trans (by simpa using h2) (by simpa using h3))

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : is_color_string -/
def isColorString : List CSymb → Bool
  | [] => true
  | .t _ :: rest => isColorString rest
  | .nt _ :: _ => false

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : grid_to_sentence_is_color_string, empty_is_color_string -/
theorem gridToSentence_isColorString (g : List (List Color10)) :
    isColorString (gridToSentence g) = true := by
  have key : ∀ (s : List Color10) (w : List CSymb),
      isColorString (s.map CSymb.t ++ w) = isColorString w := by
    intro s w; induction s with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction g with
  | nil => rfl
  | cons r rest ih =>
      simp only [gridToSentence, List.flatMap_cons, rowToSentence] at ih ⊢
      rw [key]; exact ih

/-- The colour grammar accepts EVERY colour string. Absent in Rocq.
  ORACLE: arc-agi/ARC2_ColorGrammar.v : grid_derives, COLOR_GRAMMAR_OK -/
theorem color_language_iff (w : List CSymb) :
    (CSteps [.nt .colorGrid] w ∧ isColorString w = true) ↔ isColorString w = true := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have : ∃ r : List Color10, w = rowToSentence r := by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons x xs ih =>
        cases x with
        | nt _ => simp [isColorString] at h
        | t c => obtain ⟨r, rfl⟩ := ih h; exact ⟨c :: r, rfl⟩
  obtain ⟨r, rfl⟩ := this
  simpa [gridToSentence] using cgrid_derives [r]

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : phase_preserving -/
def PhasePreserving (σ : Color10 → Color10) : Prop := ∀ c, colorPhase (σ c) = colorPhase c

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : id_phase_preserving, compose_phase_preserving -/
theorem phasePreserving_id_comp :
    PhasePreserving id ∧
      ∀ σ τ, PhasePreserving σ → PhasePreserving τ → PhasePreserving (σ ∘ τ) :=
  ⟨fun _ => rfl, fun _ τ hs ht c => (hs (τ c)).trans (ht c)⟩

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : recolor_grid, recolor_row -/
def recolorGrid (σ : Color10 → Color10) (g : List (List Color10)) : List (List Color10) :=
  g.map (List.map σ)

/-- Holds for every `σ`: phase preservation plays no role.
  ORACLE: arc-agi/ARC2_ColorGrammar.v : recolor_grid_still_derives, swap_C1_C5_grid_derives -/
theorem recolor_grid_still_derives (σ : Color10 → Color10) (g : List (List Color10)) :
    CSteps [.nt .colorGrid] (gridToSentence (recolorGrid σ g)) := cgrid_derives _

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : swap_C1_C5 -/
def swapC1C5 : Color10 → Color10
  | .C1 => .C5
  | .C5 => .C1
  | c => c

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : swap_C1_C5_phase_preserving, swap_C1_C5_involution -/
theorem swapC1C5_spec : PhasePreserving swapC1C5 ∧ ∀ c, swapC1C5 (swapC1C5 c) = c :=
  ⟨fun c => by cases c <;> rfl, fun c => by cases c <;> rfl⟩

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : count_phase_in_row -/
def countPhaseInRow (ph : Phase) (r : List Color10) : Nat :=
  (r.filter (fun c => colorPhase c == ph)).length

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : row_phase_partition -/
theorem row_phase_partition (r : List Color10) :
    countPhaseInRow .background r + countPhaseInRow .I r + countPhaseInRow .N r +
      countPhaseInRow .F r = r.length := by
  induction r with
  | nil => rfl
  | cons c rest ih =>
      simp only [countPhaseInRow, List.filter_cons] at ih ⊢
      cases c <;> simp [colorPhase] at ih ⊢ <;> omega

/-! ## `ARC2_ComposeGrammar.v` -- the transform AST -/

open TDLean.ARC (flipH flipV rotate90 rotate180 rotate270 transpose)

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : keep_largest, keep_smallest, recolor_by_size,
  fill_background (each `fun g => g`, "placeholder") -/
def placeholder (g : Grid) : Grid := g

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : count_to_color -/
def countToColor (g : Grid) : Grid := [[g.length]]

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : Transform -/
inductive Transform
  | identity | flipH | flipV | rotate90 | rotate180 | rotate270 | transpose
  | keepLargest | keepSmallest | recolorBySize | countToColor | fillBackground
  | compose : Transform → Transform → Transform
  deriving DecidableEq, Repr

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : eval -/
def eval : Transform → Grid → Grid
  | .identity => id
  | .flipH => flipH
  | .flipV => flipV
  | .rotate90 => rotate90
  | .rotate180 => rotate180
  | .rotate270 => rotate270
  | .transpose => transpose
  | .keepLargest => placeholder
  | .keepSmallest => placeholder
  | .recolorBySize => placeholder
  | .countToColor => countToColor
  | .fillBackground => placeholder
  | .compose t1 t2 => eval t1 ∘ eval t2

/-- The functor laws (Rocq's `FunctorData` record).
  ORACLE: arc-agi/ARC2_ComposeGrammar.v : eval_is_functor, eval_identity, eval_compose_def,
  compose_id_left, compose_id_right, compose_assoc_syntactic, arc_id_left, arc_id_right,
  arc_compose_assoc, three_bracketings_equal -/
theorem eval_functor :
    eval .identity = id ∧ (∀ t1 t2, eval (.compose t1 t2) = eval t1 ∘ eval t2) ∧
      (∀ t, eval (.compose .identity t) = eval t) ∧ (∀ t, eval (.compose t .identity) = eval t) ∧
      ∀ t1 t2 t3, eval (.compose (.compose t1 t2) t3) = eval (.compose t1 (.compose t2 t3)) :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : is_atomic -/
def isAtomic : Transform → Bool
  | .compose _ _ => false
  | _ => true

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : flatten -/
def flatten : Transform → List Transform
  | .compose t1 t2 => flatten t1 ++ flatten t2
  | .identity => []
  | t => [t]

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : rebuild -/
def rebuild : List Transform → Transform
  | [] => .identity
  | t :: rest => .compose t (rebuild rest)

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : normalize -/
def normalize (t : Transform) : Transform := rebuild (flatten t)

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : eval_rebuild_app -/
theorem eval_rebuild_append (xs ys : List Transform) :
    eval (rebuild (xs ++ ys)) = eval (rebuild xs) ∘ eval (rebuild ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rebuild, eval, ih, Function.comp_assoc]

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : normalize_preserves -/
theorem normalize_preserves (t : Transform) : eval (normalize t) = eval t := by
  induction t with
  | compose t1 t2 ih1 ih2 =>
      simp only [normalize, flatten] at ih1 ih2 ⊢
      rw [eval_rebuild_append, ih1, ih2]; rfl
  | _ => rfl

/-- `normalize` is idempotent: the normal form is a list of atoms. Absent in Rocq.
  ORACLE: arc-agi/ARC2_ComposeGrammar.v -- auxiliary to this port -/
theorem normalize_normalize (t : Transform) : normalize (normalize t) = normalize t := by
  have h : ∀ xs : List Transform, (∀ x ∈ xs, isAtomic x = true ∧ x ≠ .identity) →
      flatten (rebuild xs) = xs := by
    intro xs hx
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        obtain ⟨ha, hi⟩ := hx x (by simp)
        have : flatten x = [x] := by cases x <;> simp_all [isAtomic, flatten]
        simp [rebuild, flatten, this, ih (fun y hy => hx y (by simp [hy]))]
  have hf : ∀ t : Transform, ∀ x ∈ flatten t, isAtomic x = true ∧ x ≠ .identity := by
    intro t; induction t with
    | compose t1 t2 ih1 ih2 =>
        intro x hx; simp only [flatten, List.mem_append] at hx
        exact hx.elim (ih1 x) (ih2 x)
    | identity => simp [flatten]
    | _ =>
        intro x hx
        simp only [flatten, List.mem_singleton] at hx
        subst hx; simp [isAtomic]
  simp only [normalize]; rw [h _ (hf t)]

/-- Four of the eleven "atomic" transforms are the identity map, so the twelve cases of
  Rocq's `eval_atomic_classification` name five copies of `id`.
  ORACLE: arc-agi/ARC2_ComposeGrammar.v : eval_atomic_classification, keep_largest,
  keep_smallest, recolor_by_size, fill_background -/
theorem placeholders_collapse :
    eval .keepLargest = id ∧ eval .keepSmallest = id ∧ eval .recolorBySize = id ∧
      eval .fillBackground = id ∧ eval .keepLargest ≠ eval .countToColor :=
  ⟨rfl, rfl, rfl, rfl, fun h => by
    have := congrFun h [[5]]; simp [eval, placeholder, countToColor] at this⟩

/-- `count_to_color` counts rows, not colours or objects.
  ORACLE: arc-agi/ARC2_ComposeGrammar.v : count_to_color -/
theorem count_to_color_counts_rows :
    countToColor [[1, 2, 3]] = [[1]] ∧ countToColor [[0], [0]] = [[2]] := ⟨rfl, rfl⟩

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : apply_seq -/
def applySeq : List Transform → Grid → Grid
  | [], g => g
  | t :: rest, g => applySeq rest (eval t g)

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : rebuild_apply_correspondence -/
theorem rebuild_apply_correspondence (ts : List Transform) (g : Grid) :
    eval (rebuild ts.reverse) g = applySeq ts g := by
  induction ts generalizing g with
  | nil => rfl
  | cons t ts ih =>
      rw [List.reverse_cons, eval_rebuild_append]
      simp [rebuild, eval, applySeq, ih]

/-- Every bracketing of four transforms evaluates to the same map.
  ORACLE: arc-agi/ARC2_ComposeGrammar.v : all_bracketings_n3, four_bracketings_equal,
  three_step_simplifies -/
theorem all_bracketings_n3 (t1 t2 t3 t4 : Transform) :
    eval (.compose (.compose (.compose t1 t2) t3) t4) =
        eval (.compose (.compose t1 (.compose t2 t3)) t4) ∧
      eval (.compose (.compose t1 (.compose t2 t3)) t4) =
        eval (.compose t1 (.compose (.compose t2 t3) t4)) ∧
      eval (.compose t1 (.compose (.compose t2 t3) t4)) =
        eval (.compose (.compose t1 t2) (.compose t3 t4)) ∧
      eval (.compose (.compose t1 t2) (.compose t3 t4)) =
        eval (.compose t1 (.compose t2 (.compose t3 t4))) :=
  ⟨rfl, rfl, rfl, rfl⟩

end TDLean.ARC.Grammar
