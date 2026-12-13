/-
  TDLean.ARC.CoqCover3 -- the unnamed results of `arc-agi/ARC2_TaskReader.v`,
  `ARC2_TaskRunner.v`, `ARC2_ColorGrammar.v`, `ARC2_Grammar.v`, `ARC2_ComposeGrammar.v`
  (phase 2 of the Coq -> Lean migration).

  Honest summary. The reader and runner facts are the serialisation bijection of
  `TDLean.ARC.Grid` and `TDLean.ARC.Reader` restated in Rocq's many small pieces; the master
  theorems `TASK_READER_OK` and `TASK_RUNNER_OK` are restated in full. The "derivation
  checks" of the reader are `fun _ => true` (vacuous). The colour grammar's terminals are a
  renaming of `Color10` (the two inverse theorems are that renaming). In
  `ARC2_ComposeGrammar.v`, four of the twelve "atomic GridMors" of the master theorem are the
  same placeholder `id` (`Grammar.placeholders_collapse`), so the twelve-way disjunction has
  eight distinct maps.
-/
import TDLean.ARC.Reader
import TDLean.ARC.Lifting
import TDLean.ARC.Grammar

namespace TDLean.ARC.CoqCover3

open TDLean.ARC

/-! ## `ARC2_ColorGrammar.v` / `ARC2_TaskReader.v`: `color10_eqb` -/

/-- Rocq's `color10_eqb` (a 10×10 match, `true` exactly on the diagonal). -/
def color10Eqb (c1 c2 : Color10) : Bool := decide (c1 = c2)

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : color10_eqb_refl color10_eqb_true_eq -/
theorem color10Eqb_spec :
    (∀ c, color10Eqb c c = true) ∧ (∀ c1 c2, color10Eqb c1 c2 = true → c1 = c2) :=
  ⟨fun c => by simp [color10Eqb], fun c1 c2 h => by simpa [color10Eqb] using h⟩

/-- Rocq's `ColorT`: a renamed copy of `Color10`. -/
inductive ColorT | T0 | T1 | T2 | T3 | T4 | T5 | T6 | T7 | T8 | T9
  deriving DecidableEq

def terminalToColor : ColorT → Color10
  | .T0 => .C0 | .T1 => .C1 | .T2 => .C2 | .T3 => .C3 | .T4 => .C4
  | .T5 => .C5 | .T6 => .C6 | .T7 => .C7 | .T8 => .C8 | .T9 => .C9

def colorToTerminal : Color10 → ColorT
  | .C0 => .T0 | .C1 => .T1 | .C2 => .T2 | .C3 => .T3 | .C4 => .T4
  | .C5 => .T5 | .C6 => .T6 | .C7 => .T7 | .C8 => .T8 | .C9 => .T9

/-- Every colour has one of the four phases (a four-constructor type).
  ORACLE: arc-agi/ARC2_ColorGrammar.v : color_phase_total -/
theorem colorPhase_total (c : Color10) :
    Grammar.colorPhase c = .background ∨ Grammar.colorPhase c = .I ∨
      Grammar.colorPhase c = .N ∨ Grammar.colorPhase c = .F := by
  cases c <;> simp [Grammar.colorPhase]

/-- ORACLE: arc-agi/ARC2_ColorGrammar.v : terminal_color_inverse color_terminal_inverse -/
theorem terminal_color_bijection :
    (∀ c, terminalToColor (colorToTerminal c) = c) ∧
    (∀ t, colorToTerminal (terminalToColor t) = t) :=
  ⟨fun c => by cases c <;> rfl, fun t => by cases t <;> rfl⟩

/-! ## `ARC2_TaskReader.v` -/
namespace TR

open TDLean.ARC.Reader

/-- Rocq's `grid_derives_check`: the constant `true` (no grammar is consulted). -/
def gridDerivesCheck (_ : CGrid) : Bool := true

theorem serialize_forall2 :
    ∀ g : CGrid, List.Forall₂ (fun r cs => cs.length = r.length) (serializeGrid g) g
  | [] => .nil
  | r :: g => .cons (by simp) (serialize_forall2 g)

theorem natToColor_out (n : Nat) (h : 10 ≤ n) : natToColor n = none := by
  cases hc : natToColor n with
  | none => rfl
  | some c =>
      have := (natToColor_isSome n).1 (by simp [hc])
      exact absurd this (by omega)

theorem parseRow_of_valid (xs : List Nat) (h : ∀ x ∈ xs, x < 10) :
    ∃ cs, parseRow xs = some cs := by
  refine ⟨xs.map natToColorTotal, (parseRow_eq_some_iff _ _).2 ?_⟩
  rw [List.map_map]
  conv_rhs => rw [← List.map_id xs]
  exact List.map_congr_left (fun x hx => toNat_natToColorTotal (h x hx))

/-- ORACLE: arc-agi/ARC2_TaskReader.v : TASK_READER_OK identity_solver_returns_input run_task_identity -/
theorem task_reader_ok :
    (∀ n c, natToColor n = some c → c.toNat = n) ∧
    (∀ c, natToColor c.toNat = some c) ∧
    (∀ n, n < 10 → ∃ c, natToColor n = some c) ∧
    (∀ n, 10 ≤ n → natToColor n = none) ∧
    (∀ xs cs, parseRow xs = some cs → cs.length = xs.length) ∧
    (∀ xs, (∀ x ∈ xs, x < 10) → ∃ cs, parseRow xs = some cs) ∧
    (∀ xs cs, parseRow xs = some cs → ∀ x ∈ xs, x < 10) ∧
    (∀ rows g, parseGrid rows = some g → g.length = rows.length) ∧
    (∀ rows g, parseGrid rows = some g →
      List.Forall₂ (fun r cs => cs.length = r.length) rows g) ∧
    (∀ rows, (∀ r ∈ rows, ∀ x ∈ r, x < 10) → ∃ g, parseGrid rows = some g) ∧
    (∀ g, parseGrid (serializeGrid g) = some g) ∧
    (∀ rows g, parseGrid rows = some g → serializeGrid g = rows) ∧
    (∀ rt, TaskValid rt → ∃ t, parseTask rt = some t) ∧
    (∀ g, gridDerivesCheck g = true) ∧
    (∀ (solve : Solver) t, (runTask solve t).length = t.test.length) ∧
    (∀ (demos : List Demo) (test : CGrid), (fun _ g => g : Solver) demos test = test) ∧
    (∀ t, runTask (fun _ g => g) t = t.test) ∧
    (∀ (solve : Solver) rt, TaskValid rt →
      ∃ outputs t, parseTask rt = some t ∧ runTask solve t = outputs ∧
        outputs.length = rt.test.length) := by
  refine ⟨fun n c => (natToColor_eq_some n c).1, fun c => (natToColor_eq_some _ _).2 rfl,
    fun n h => Option.isSome_iff_exists.1 ((natToColor_isSome n).2 h), natToColor_out,
    fun xs cs h => ?_, parseRow_of_valid, fun xs cs h x hx => ?_,
    fun rows g h => ?_, fun rows g h => ?_,
    fun rows h => Option.isSome_iff_exists.1 ((parseGrid_isSome_iff rows).2 h),
    fun g => (parseGrid_eq_some_iff _ _).2 rfl, fun rows g h => (parseGrid_eq_some_iff _ _).1 h,
    fun rt h => Option.isSome_iff_exists.1 ((parseTask_isSome_iff rt).2 h),
    fun _ => rfl, fun solve t => by simp [runTask], fun _ _ => rfl,
    fun t => by simp [runTask], fun solve rt h => ?_⟩
  · rw [← (parseRow_eq_some_iff _ _).1 h, List.length_map]
  · rw [← (parseRow_eq_some_iff _ _).1 h] at hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact toNat_lt c
  · rw [← (parseGrid_eq_some_iff _ _).1 h, serializeGrid, List.length_map]
  · rw [← (parseGrid_eq_some_iff _ _).1 h]; exact serialize_forall2 g
  · obtain ⟨t, ht, hl⟩ := parse_then_run solve rt h
    exact ⟨_, t, ht, rfl, hl⟩

end TR

/-! ## `ARC2_TaskRunner.v` -/
namespace RN

open TDLean.ARC.Lifting

/-- ORACLE: arc-agi/ARC2_TaskRunner.v : nat_to_color_total_in_range nat_to_color_total_round_trip deserialize_serialize_row deserialize_serialize_grid serialize_row_length serialize_grid_length deserialize_row_length deserialize_grid_length serialize_demos_cons -/
theorem serialisation_facts :
    (∀ n c, natToColor n = some c → natToColorTotal n = c) ∧
    (∀ c, natToColorTotal c.toNat = c) ∧
    (∀ r : List Color10, (r.map Color10.toNat).map natToColorTotal = r) ∧
    (∀ g, deserializeGrid (serializeGrid g) = g) ∧
    (∀ r : List Color10, (r.map Color10.toNat).length = r.length) ∧
    (∀ g, (serializeGrid g).length = g.length) ∧
    (∀ r : List Nat, (r.map natToColorTotal).length = r.length) ∧
    (∀ g, (deserializeGrid g).length = g.length) ∧
    (∀ d ds, serializeDemos (d :: ds) = (serializeGrid d.1, serializeGrid d.2) :: serializeDemos ds) := by
  refine ⟨fun n c h => by simp [natToColorTotal, h], natToColorTotal_toNat, fun r => ?_,
    deserialize_serialize, fun r => List.length_map _, fun g => List.length_map _,
    fun r => List.length_map _, fun g => List.length_map _, fun _ _ => rfl⟩
  have := deserialize_serialize [r]
  simpa [deserializeGrid, serializeGrid] using this

/-- The totality theorems are `∃ g, f x = g` (vacuous); the two lifting laws are
  `Lifting.soundness_lifts_general`.
  ORACLE: arc-agi/ARC2_TaskRunner.v : bind_solver_total kleisli_color_solver_total run_task_kleisli_color_total bind_solver_preserves_row_count bind_solver_returns_test bind_solver_commutes_on_color_image -/
theorem bind_facts :
    (∀ ns (demos : List Demo) test, ∃ g, bindSolver ns demos test = g) ∧
    (∀ (demos : List Demo) test, ∃ g, kleisliColor demos test = g) ∧
    (∀ t, ∃ outputs, runTask kleisliColor t = outputs) ∧
    (∀ ns (demos : List Demo) test,
      (ns (serializeDemos demos) (serializeGrid test)).length = (bindSolver ns demos test).length) ∧
    (∀ ns (demos : List Demo) test,
      ns (serializeDemos demos) (serializeGrid test) = serializeGrid test →
        bindSolver ns demos test = test) ∧
    (∀ ns (demos : List Demo) test gColor,
      ns (serializeDemos demos) (serializeGrid test) = serializeGrid gColor →
        bindSolver ns demos test = gColor) :=
  ⟨fun _ _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩,
    fun _ _ _ => by simp [bindSolver, deserializeGrid],
    fun ns ds test h => soundness_lifts_general ns ds test test h,
    fun ns ds test g h => soundness_lifts_general ns ds test g h⟩

/-- ORACLE: arc-agi/ARC2_TaskRunner.v : TASK_RUNNER_OK -/
theorem task_runner_ok :
    (∀ c, natToColorTotal c.toNat = c) ∧ (∀ g, deserializeGrid (serializeGrid g) = g) ∧
    (∀ g1 g2, serializeGrid g1 = serializeGrid g2 → g1 = g2) ∧
    (∀ g, (serializeGrid g).length = g.length) ∧ (∀ g, (deserializeGrid g).length = g.length) ∧
    (∀ ns (demos : List Demo) test, ∃ g, bindSolver ns demos test = g) ∧
    (∀ (demos : List Demo) test, ∃ g, kleisliColor demos test = g) ∧
    (∀ (demos : List Demo) test, bindSolver (fun _ g => g) demos test = test) ∧
    (∀ (demos : List Demo) test,
      bindSolver (fun _ g => g) demos test = (fun _ g => g : Solver) demos test) ∧
    (∀ gi go (rest : List Demo), kleisliColor ((gi, go) :: rest) gi = go) ∧
    (∀ ns (demos : List Demo) test gColor,
      ns (serializeDemos demos) (serializeGrid test) = serializeGrid gColor →
        bindSolver ns demos test = gColor) ∧
    (∀ ns (demos : List Demo) test,
      ns (serializeDemos demos) (serializeGrid test) = serializeGrid test →
        bindSolver ns demos test = test) ∧
    (∀ (solve : Solver) t, (runTask solve t).length = t.test.length) ∧
    (∀ t, ∃ outputs, runTask kleisliColor t = outputs) ∧
    (∀ gi go (rest : List Demo) tests,
      runTask kleisliColor ⟨(gi, go) :: rest, gi :: tests⟩ =
        go :: runTask kleisliColor ⟨(gi, go) :: rest, tests⟩) ∧
    (∀ gi go (rest : List Demo),
      demoLookup (serializeDemos ((gi, go) :: rest)) (serializeGrid gi) =
        some (serializeGrid go)) := by
  refine ⟨natToColorTotal_toNat, deserialize_serialize, fun g1 g2 h => ?_,
    fun g => List.length_map _, fun g => List.length_map _, bind_facts.1, bind_facts.2.1,
    bind_identity, bind_identity, demo_recovery_soundness, bind_facts.2.2.2.2.2,
    bind_facts.2.2.2.2.1, runTask_length, bind_facts.2.2.1, runTask_recovers_demo_test,
    fun gi go rest => by simp [serializeDemos, demoLookup, gridEqb_refl]⟩
  rw [← deserialize_serialize g1, h, deserialize_serialize]

end RN

/-! ## `ARC2_Grammar.v` -/
namespace GR

open TDLean.ARC.Grammar

/-- Rocq's `TransformName`. -/
inductive TransformName
  | identity | flipH | flipV | rotate90 | rotate180 | rotate270 | transpose
  | keepLargest | keepSmallest | recolorBySize | countToColor | fillBackground
  | recolor : Nat → Nat → TransformName
  | compose : TransformName → TransformName → TransformName

def transformTerminalMarker : TransformName → Option Nat
  | .flipH => some 1 | .flipV => some 2 | .rotate90 => some 3 | .rotate180 => some 4
  | .rotate270 => some 5 | .transpose => some 6 | .keepLargest => some 7
  | .keepSmallest => some 8 | .recolorBySize => some 9 | .countToColor => some 10
  | .fillBackground => some 11 | _ => none

/-- ORACLE: arc-agi/ARC2_Grammar.v : atomic_transform_derives -/
theorem atomic_transform_marker (t : TransformName) :
    transformTerminalMarker t = none ∨
      ∃ m, 1 ≤ m ∧ m ≤ 11 ∧ transformTerminalMarker t = some m := by
  cases t <;> simp [transformTerminalMarker]

theorem step_middle (nt : NonTerminal) (rhs suff : Sentential) (hd : Deriv nt rhs) :
    ∀ pref : Sentential, Step (pref ++ .nt nt :: suff) (pref ++ rhs ++ suff)
  | [] => .here hd
  | p :: ps => .skip (step_middle nt rhs suff hd ps)

/-- ORACLE: arc-agi/ARC2_Grammar.v : steps_middle_swap -/
theorem steps_middle_swap (pref : Sentential) (nt : NonTerminal) (rhs suff : Sentential)
    (hd : Deriv nt rhs) : Steps (pref ++ .nt nt :: suff) (pref ++ rhs ++ suff) :=
  steps_one (step_middle nt rhs suff hd pref)

end GR

/-! ## `ARC2_ComposeGrammar.v` -/
namespace CG

open TDLean.ARC.Grammar

/-- ORACLE: arc-agi/ARC2_ComposeGrammar.v : apply_compose_split -/
theorem apply_compose_split (t1 t2 : Transform) (test : Grid) :
    eval (.compose t1 t2) test = eval t1 (eval t2 test) := rfl

/-- The master theorem. Conjunct (10), the twelve-way classification of atomic evaluations,
  holds with four of the twelve maps equal to `id` (`Grammar.placeholders_collapse`).
  ORACLE: arc-agi/ARC2_ComposeGrammar.v : COMPOSE_GRAMMAR_OK -/
theorem compose_grammar_ok :
    eval .identity = id ∧ (∀ t1 t2, eval (.compose t1 t2) = eval t1 ∘ eval t2) ∧
    (∀ t, eval (.compose .identity t) = eval t) ∧ (∀ t, eval (.compose t .identity) = eval t) ∧
    (∀ t1 t2 t3, eval (.compose (.compose t1 t2) t3) = eval (.compose t1 (.compose t2 t3))) ∧
    (∀ t, eval (normalize t) = eval t) ∧
    eval (.compose (.compose .rotate90 .flipH) .identity) = eval .rotate90 ∘ eval .flipH ∧
    (∀ t1 t2 t3 t4, eval (.compose (.compose (.compose t1 t2) t3) t4) =
      eval (.compose t1 (.compose t2 (.compose t3 t4)))) ∧
    (∀ t1 t2 test, eval (.compose t1 t2) test = eval t1 (eval t2 test)) ∧
    (∀ t, isAtomic t = true →
      eval t = id ∨ eval t = flipH ∨ eval t = flipV ∨ eval t = rotate90 ∨
      eval t = rotate180 ∨ eval t = rotate270 ∨ eval t = transpose ∨
      eval t = placeholder ∨ eval t = Grammar.countToColor) := by
  refine ⟨rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, normalize_preserves,
    rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun t ht => ?_⟩
  cases t <;> simp [isAtomic, eval] at ht ⊢

end CG

end TDLean.ARC.CoqCover3
