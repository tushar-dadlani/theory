/-
  TDLean.Symbols.CoqCover31 -- the unnamed results of `03-symbol-triangle/TriadicMeasure.v`.

  Definitions transcribed verbatim (`Sym3 = I | N | F` in that file's order, `Event = ℕ → Bool`,
  `measure_phase`, `phase_complement`, `MeasObj`, `integrate`, `Component4`,
  `measure_metric`, `phase_compose`). All 28 results are PORTED/TABLE:
  * the σ-algebra laws are pointwise Boolean identities (`event_laws`);
  * the phase, integrate and 84-cell facts are finite tables (`measure_table`).

  Honest reading. Nothing here is a measure: `measure_phase A` looks only at `A 0` and `A 1`
  (so the event `{0, 1}` has "total measure" `I`, `measure_phase_probe_only`), and there is no
  additivity. "Qualitative additivity" is the single evaluation
  `measure_phase (∅ ∪ Ω) = I`. The file checks the complement law only on `∅` and `Ω`; it holds
  for every event (`measure_phase_compl`, new here).

  Tier: L1.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import TDLean.Core.ListDecide

-- choice-free `decide` over enumerated types (TDLean.Core.ListDecide, LEDGER §2)
attribute [local instance high] TDLean.Core.ListDecide.decForall
  TDLean.Core.ListDecide.decExists

namespace TDLean.Symbols.CoqCover31

/-- `TriadicMeasure.v : Sym3`, verbatim. -/
inductive Sym3 | I | N | F
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Sym3 :=
  ⟨Sym3.enumList, fun x => List.mem_of_getElem? (Sym3.enumList_getElem?_ctorIdx_eq x)⟩

open Sym3

abbrev Event := ℕ → Bool
def empty_event : Event := fun _ => false
def full_event : Event := fun _ => true
def event_compl (A : Event) : Event := fun n => !(A n)
def event_inter (A B : Event) : Event := fun n => A n && B n
def event_union (A B : Event) : Event := fun n => A n || B n

def measure_phase (A : Event) : Sym3 :=
  match A 0, A 1 with
  | false, false => F
  | true, true => I
  | _, _ => N

def phase_complement : Sym3 → Sym3 | I => F | F => I | N => N

inductive MeasObj
  | M_event_certain | M_event_partial | M_event_null | M_integral
  | M_value_one | M_value_partial | M_value_zero
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum MeasObj :=
  ⟨MeasObj.enumList, fun x => List.mem_of_getElem? (MeasObj.enumList_getElem?_ctorIdx_eq x)⟩

open MeasObj

def integrate : MeasObj → MeasObj
  | M_event_certain => M_value_one
  | M_event_partial => M_value_partial
  | M_event_null => M_value_zero
  | M_integral => M_integral
  | other => other

inductive Component4 | Pos | Dir | Mag | Phase
  deriving DecidableEq, Fintype, Repr
-- choice-free enumeration for `decide` (TDLean.Core.ListDecide)
private instance : TDLean.Core.ListDecide.Enum Component4 :=
  ⟨Component4.enumList, fun x => List.mem_of_getElem? (Component4.enumList_getElem?_ctorIdx_eq x)⟩

open Component4

def all_phases : List Sym3 := [I, N, F]
def all_meas_objs : List MeasObj :=
  [M_event_certain, M_event_partial, M_event_null, M_integral, M_value_one, M_value_partial,
    M_value_zero]
def all_meas_components : List Component4 := [Pos, Dir, Mag, Phase]

def measure_metric : List (Sym3 × MeasObj × Component4) :=
  all_phases.flatMap fun p => all_meas_objs.flatMap fun m => all_meas_components.map fun c => (p, m, c)

def phase_compose : Sym3 → Sym3 → Sym3
  | F, x => x
  | x, F => x
  | I, _ => I
  | _, I => I
  | N, N => N

/-- The event (σ-algebra) laws, pointwise.
  ORACLE: 03-symbol-triangle/TriadicMeasure.v : sigma_compl_total sigma_compl_involutive sigma_inter_compl_self sigma_union_compl_self de_morgan_union de_morgan_inter K1_three_phases -/
theorem event_laws :
    (∀ A : Event, ∃ B, B = event_compl A) ∧
    (∀ (A : Event) n, event_compl (event_compl A) n = A n) ∧
    (∀ (A : Event) n, event_inter A (event_compl A) n = empty_event n) ∧
    (∀ (A : Event) n, event_union A (event_compl A) n = full_event n) ∧
    (∀ (A B : Event) n,
      event_compl (event_union A B) n = event_inter (event_compl A) (event_compl B) n) ∧
    (∀ (A B : Event) n,
      event_compl (event_inter A B) n = event_union (event_compl A) (event_compl B) n) ∧
    (∀ A : Event, measure_phase A = I ∨ measure_phase A = N ∨ measure_phase A = F) := by
  refine ⟨fun A => ⟨_, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A n; simp only [event_compl]; cases A n <;> rfl
  · intro A n; simp only [event_inter, event_compl, empty_event]; cases A n <;> rfl
  · intro A n; simp only [event_union, event_compl, full_event]; cases A n <;> rfl
  · intro A B n; simp only [event_compl, event_union, event_inter]; cases A n <;> cases B n <;> rfl
  · intro A B n; simp only [event_compl, event_union, event_inter]; cases A n <;> cases B n <;> rfl
  · intro A; cases measure_phase A <;> simp

/-- The finite tables of the file, and its master conjunction.
  ORACLE: 03-symbol-triangle/TriadicMeasure.v : three_phases mu_empty_is_F mu_full_is_I mu_union_empty_full F_phase_under_union I_phase_under_union phase_complement_involutive mu_compl_empty mu_compl_full seven_measure_objects integrate_certain integrate_partial integrate_null four_measure_components measure_metric_is_84 measure_metric_complete K2_total_measure K3_phase_F_identity K3_phase_I_absorbs K3_phase_NN MEASURE_THROUGH_TRIADIC_LENS -/
theorem measure_table :
    (∀ s : Sym3, s = I ∨ s = N ∨ s = F) ∧
    measure_phase empty_event = F ∧ measure_phase full_event = I ∧
    measure_phase (event_union empty_event full_event) = I ∧
    measure_phase (event_union empty_event empty_event) = F ∧
    measure_phase (event_union full_event full_event) = I ∧
    (∀ s, phase_complement (phase_complement s) = s) ∧
    measure_phase (event_compl empty_event) = phase_complement (measure_phase empty_event) ∧
    measure_phase (event_compl full_event) = phase_complement (measure_phase full_event) ∧
    (∀ m : MeasObj, m = M_event_certain ∨ m = M_event_partial ∨ m = M_event_null ∨
      m = M_integral ∨ m = M_value_one ∨ m = M_value_partial ∨ m = M_value_zero) ∧
    (integrate M_event_certain = M_value_one ∧ integrate M_event_partial = M_value_partial ∧
      integrate M_event_null = M_value_zero) ∧
    (∀ c : Component4, c = Pos ∨ c = Dir ∨ c = Mag ∨ c = Phase) ∧
    measure_metric.length = 84 ∧
    (∀ p m c, (p, m, c) ∈ measure_metric) ∧
    (∀ s, phase_compose F s = s ∧ phase_compose s F = s) ∧
    (∀ s, s ≠ F → phase_compose I s = I) ∧
    phase_compose N N = N := by
  decide

/-- New: the complement law holds for every event, not only `∅` and `Ω`. -/
theorem measure_phase_compl (A : Event) :
    measure_phase (event_compl A) = phase_complement (measure_phase A) := by
  simp only [measure_phase, event_compl]; cases A 0 <;> cases A 1 <;> rfl

/-- `measure_phase` reads two probes only: the two-point event `{0, 1}` gets the phase of `Ω`. -/
theorem measure_phase_probe_only : measure_phase (fun n => decide (n ≤ 1)) = I := by decide

end TDLean.Symbols.CoqCover31
