/-
  TDLean.ARC.GHSBridge -- "ARC-AGI in the GHS framework" and the "AGI benchmark
  architecture": two inconsistent axioms and two types with no closed inhabitant.

  ORACLE: arc-agi/ARC_AGI_GHS.v, arc-agi/agi_bench.v

  WHAT THE ROCQ FILES PROVE.
  * `ARC_AGI_GHS.v` rests on four axioms. `arc_has_unique_rule` says every task (finite list
    of input/output grids) has EXACTLY ONE function `Grid → Grid` matching its examples.
    That is false for every task: a matching function can be changed off the finitely many
    inputs (`arc_has_unique_rule_false`), and for a task with two examples sharing an input
    and differing in output no function matches at all. `feedback_converges` asserts a
    matching rule exists for every task, so it is inconsistent the same way
    (`feedback_converges_false`), and so is the headline `GHS_solves_ARC`
    (`GHS_solves_ARC_false`). `transformer_is_effect_zone` and
    `transformer_distribution_bound` conclude `True` / `∃ R, True` (provable).
    `ghs_arc_locate` is the identity, `ghs_arc_solve` returns the test input, and
    `ARC_AGI_GHS_definition` is satisfied by a record whose fields are `eq_refl` and `I`.
  * `agi_bench.v` declares `MapOperator A`, a coinductive stream of `A`, and inductive
    `Nat`, `Integer`, `Rational` whose EVERY constructor takes a `MapOperator` of the type
    being defined; it postulates `zero_witness : MapOperator Nat` and
    `int_witness : MapOperator Integer` because nothing closed inhabits them. In the set model
    (streams as functions `ℕ → A`) these types are empty: here `GNat`, `GInt` are the
    inductive types with stream arguments `ℕ → _`, and `GNat.isEmpty`, `GInt.isEmpty` show
    that both axioms are false there. The two "theorems" are `∃ op, op = x`.
-/
import TDLean.ARC.Grid
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Rat.Defs

namespace TDLean.ARC.GHSBridge

open TDLean.ARC

/-! ## `ARC_AGI_GHS.v` -/

/-- ORACLE: arc-agi/ARC_AGI_GHS.v : ARCExample -/
structure ARCExample where
  input : Grid
  output : Grid

/-- ORACLE: arc-agi/ARC_AGI_GHS.v : ARCTask -/
structure ARCTask where
  training : List ARCExample
  testInput : Grid

/-- A rule fits the training examples. ORACLE: arc-agi/ARC_AGI_GHS.v : arc_has_unique_rule -/
def Fits (T : ARCTask) (R : Grid → Grid) : Prop := ∀ ex ∈ T.training, R ex.input = ex.output

/-- A grid longer than every grid of a list.
  ORACLE: arc-agi/ARC_AGI_GHS.v -- auxiliary to this port -/
def fresh (l : List Grid) : Grid := List.replicate ((l.map List.length).sum + 1) []

/-- ORACLE: arc-agi/ARC_AGI_GHS.v -- auxiliary to this port -/
theorem length_le_sum : ∀ {l : List Grid} {x : Grid}, x ∈ l → x.length ≤ (l.map List.length).sum
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by simp only [List.map_cons, List.sum_cons]; have := length_le_sum h; omega

/-- ORACLE: arc-agi/ARC_AGI_GHS.v -- auxiliary to this port -/
theorem fresh_not_mem (l : List Grid) : fresh l ∉ l := by
  intro h
  have hle := length_le_sum h
  simp only [fresh, List.length_replicate] at hle
  omega

/-- **Correction.** No task has a unique rule: any fitting rule can be altered on a grid
  that is not a training input.
  ORACLE: arc-agi/ARC_AGI_GHS.v : arc_has_unique_rule -/
theorem not_unique_rule (T : ARCTask) : ¬ ∃! R : Grid → Grid, Fits T R := by
  rintro ⟨R, hR, huniq⟩
  let g := fresh (T.training.map ARCExample.input)
  let R' : Grid → Grid := fun x => if x = g then R x ++ [[]] else R x
  have hfit : Fits T R' := by
    intro ex hex
    have hne : ex.input ≠ g := by
      intro h
      apply fresh_not_mem (T.training.map ARCExample.input)
      rw [show fresh (T.training.map ARCExample.input) = ex.input from h.symm]
      exact List.mem_map_of_mem hex
    simp only [R', if_neg hne]
    exact hR ex hex
  have h := congrFun (huniq R' hfit) g
  simp only [R', if_pos rfl] at h
  have := congrArg List.length h
  rw [List.length_append] at this
  exact Nat.succ_ne_self _ this

/-- The axiom `arc_has_unique_rule` is inconsistent.
  ORACLE: arc-agi/ARC_AGI_GHS.v : arc_has_unique_rule -/
theorem arc_has_unique_rule_false : ¬ ∀ T : ARCTask, ∃! R : Grid → Grid, Fits T R :=
  fun h => not_unique_rule ⟨[], []⟩ (h ⟨[], []⟩)

/-- A task no rule fits: one input, two outputs.
  ORACLE: arc-agi/ARC_AGI_GHS.v -- auxiliary to this port -/
def badTask : ARCTask := ⟨[⟨[], []⟩, ⟨[], [[]]⟩], []⟩

/-- ORACLE: arc-agi/ARC_AGI_GHS.v -- auxiliary to this port -/
theorem badTask_unfit (R : Grid → Grid) : ¬ Fits badTask R := by
  intro h
  have h1 := h ⟨[], []⟩ (by simp [badTask])
  have h2 := h ⟨[], [[]]⟩ (by simp [badTask])
  simp only at h1 h2
  rw [h1] at h2
  exact absurd h2 (by simp)

/-- ORACLE: arc-agi/ARC_AGI_GHS.v : GHSState -/
structure GHSState where
  rule : Grid → Grid
  coordinate : ℚ
  distance : ℚ

/-- The axiom `feedback_converges` is inconsistent (at `badTask`).
  ORACLE: arc-agi/ARC_AGI_GHS.v : feedback_converges -/
theorem feedback_converges_false :
    ¬ ∀ (T : ARCTask) (_ : GHSState), ∃ (n : ℕ) (final : GHSState),
      n ≤ 7 ∧ final.distance = 0 ∧ Fits T final.rule := by
  intro h
  obtain ⟨_, fin, _, _, hf⟩ := h badTask ⟨id, 0, 1⟩
  exact badTask_unfit _ hf

/-- The headline `GHS_solves_ARC` is false (at `badTask`).
  ORACLE: arc-agi/ARC_AGI_GHS.v : GHS_solves_ARC -/
theorem GHS_solves_ARC_false :
    ¬ ∀ T : ARCTask, ∃ (R : Grid → Grid) (n : ℕ), n ≤ 7 ∧ Fits T R ∧
      ∃ sol : Grid, sol = R T.testInput := by
  intro h
  obtain ⟨R, _, _, hf, _⟩ := h badTask
  exact badTask_unfit R hf

/-- The honest statement: a rule fits iff no two examples share an input with different
  outputs. Absent in Rocq. ORACLE: arc-agi/ARC_AGI_GHS.v : arc_has_unique_rule -/
theorem exists_fit_iff (T : ARCTask) :
    (∃ R, Fits T R) ↔ ∀ e₁ ∈ T.training, ∀ e₂ ∈ T.training, e₁.input = e₂.input →
      e₁.output = e₂.output := by
  constructor
  · rintro ⟨R, hR⟩ e₁ h₁ e₂ h₂ he
    rw [← hR e₁ h₁, ← hR e₂ h₂, he]
  · intro h
    classical
    refine ⟨fun g => ((T.training.find? (fun e => e.input = g)).map ARCExample.output).getD g,
      fun ex hex => ?_⟩
    obtain ⟨e, he⟩ : ∃ e, T.training.find? (fun e => e.input = ex.input) = some e := by
      cases hf : T.training.find? (fun e => decide (e.input = ex.input)) with
      | none =>
          have := List.find?_eq_none.1 hf ex hex
          simp at this
      | some e => exact ⟨e, rfl⟩
    have hmem := List.mem_of_find?_eq_some he
    have hin : e.input = ex.input := by simpa using List.find?_some he
    simp only [he, Option.map_some, Option.getD_some]
    exact h e hmem ex hex hin

/-! ## `agi_bench.v`: stream-guarded inductives are empty in the set model -/

/-- `Nat` of `agi_bench.v`, with `MapOperator Nat` read as streams `ℕ → GNat`.
  ORACLE: arc-agi/agi_bench.v : Nat, MapOperator -/
inductive GNat
  | zero : (ℕ → GNat) → GNat
  | succ : GNat → (ℕ → GNat) → GNat

/-- `GNat` is empty, so `zero_witness : MapOperator Nat` has no model in which streams are
  functions. ORACLE: arc-agi/agi_bench.v : zero_witness -/
theorem GNat.isEmpty : IsEmpty GNat :=
  ⟨fun n => GNat.rec (motive := fun _ => False) (fun _ ih => ih 0) (fun _ _ ih _ => ih) n⟩

/-- ORACLE: arc-agi/agi_bench.v : zero_witness -/
theorem zero_witness_false : IsEmpty (ℕ → GNat) :=
  ⟨fun f => GNat.isEmpty.false (f 0)⟩

/-- `Integer` of `agi_bench.v`, streams as functions.
  ORACLE: arc-agi/agi_bench.v : Integer -/
inductive GInt
  | pos : GNat → (ℕ → GInt) → GInt
  | neg : GNat → (ℕ → GInt) → GInt
  | zeroInt : (ℕ → GInt) → GInt

/-- ORACLE: arc-agi/agi_bench.v : int_witness -/
theorem GInt.isEmpty : IsEmpty GInt :=
  ⟨fun n => GInt.rec (motive := fun _ => False) (fun _ _ ih => ih 0) (fun _ _ ih => ih 0)
    (fun _ ih => ih 0) n⟩

end TDLean.ARC.GHSBridge
