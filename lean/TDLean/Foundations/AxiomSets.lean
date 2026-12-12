/-
  TDLean.Foundations.AxiomSets -- the axiom sets of the Gödelian / observer / collapse files,
  stated as hypotheses (never asserted) and refuted or shown vacuous.

  Each Rocq file below postulates a "formal system" with `Parameter`s and `Axiom`s. Each axiom
  set is restated here as a `structure` whose fields are the axioms verbatim. The structure is
  never inhabited by assumption: we prove that it is empty (`→ False`: the file proves `False`)
  or that its key predicate is always false (so every theorem of the file that assumes it is
  vacuous).

  | Rocq | Finding | Lean |
  |---|---|---|
  | `declared_contradiction.v:40,43,69,71` | inconsistent (LEDGER §3.4); all four axioms are needed | `DeclaredContradiction.false` |
  | `cascade_conservation.v:17 A1` | inconsistent (LEDGER §3.4) | `cascade_A1_false` |
  | `godelian_space.v:112,117,153-158,491` | consistent, but every system is **inconsistent** | `GodelianSpaceAxioms.not_consistent` |
  | `CollapseStability.v:76,88` | `consistent F_C` is refutable: every "stability" theorem is vacuous | `CollapseStabilityAxioms.not_consistent_F_C` |
  | `collapse_axiom.v:248,310,332` | a collapse-founded system proves nothing | `CollapseAxioms.proves_nothing` |
  | `ObserverInstability.v:159,165,174` | each of the three axioms proves `False` | `cause_perturbation_false`, `effect_perturbation_false`, `self_observation_false` |
  | `PhilosopherGap.v:322` | false (`F_gap n` avoids a neighbourhood of `3/10`) | `godel_gap_approached_false` |
-/
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TDLean.Foundations.AxiomSets

/-! ## `declared_contradiction.v` -/

/-- ORACLE: 00-foundations/declared_contradiction.v : F_C_proves_godel, godel_second,
  F_C_has_model, model_implies_consistent -- the four axioms, verbatim. -/
structure DeclaredContradiction (Sys : Type*) where
  proves : Sys → Prop → Prop
  F_C : Sys
  godel_sentence : Sys → Prop
  has_model : Sys → Prop
  F_C_proves_godel : proves F_C (godel_sentence F_C)
  godel_second : ∀ F, ¬ proves F False → ¬ proves F (godel_sentence F)
  F_C_has_model : has_model F_C
  model_implies_consistent : ∀ F, has_model F → ¬ proves F False

/-- ORACLE: 00-foundations/declared_contradiction.v : the_open_question -- the axiom set proves
  `False`, intuitionistically (no `NNPP` needed). -/
theorem DeclaredContradiction.false {Sys : Type*} (A : DeclaredContradiction Sys) : False :=
  A.godel_second A.F_C (A.model_implies_consistent A.F_C A.F_C_has_model) A.F_C_proves_godel

/-- Each axiom is needed: dropping `godel_second` leaves a model (`proves F P := P`). -/
theorem declaredContradiction_minus_godel_second :
    ∃ (proves : Unit → Prop → Prop) (gs : Unit → Prop) (hm : Unit → Prop),
      proves () (gs ()) ∧ hm () ∧ ∀ F, hm F → ¬ proves F False :=
  ⟨fun _ P => P, fun _ => True, fun _ => True, trivial, trivial, fun _ _ h => h⟩

/-! ## `cascade_conservation.v` -/

/-- ORACLE: 00-foundations/cascade_conservation.v : A1 -- `∀ p q : Prop, p → q` is
  inconsistent. -/
theorem cascade_A1_false (A1 : ∀ p q : Prop, p → q) : False := A1 True False trivial

/-! ## `godelian_space.v` -/

/-- ORACLE: 00-foundations/godelian_space.v : augment_stronger, augment_consistent,
  position_bounds, PNP_position, flow_decreases_entropy -- the five axioms that interact
  (verbatim, with `entropy F d = (godel_position F - dimension_position d)²`,
  `gradient_flow_step F d = augment F`, and `dimension_position DimPNP = 1 - 1 = 0`). -/
structure GodelianSpaceAxioms (Sys D : Type*) where
  consistent : Sys → Prop
  pos : Sys → ℝ
  augment : Sys → Sys
  dimPos : D → ℝ
  PNP : D
  position_bounds : ∀ F, 0 ≤ pos F ∧ pos F ≤ 1
  augment_stronger : ∀ F, consistent F → pos F < pos (augment F)
  augment_consistent : ∀ F, consistent F → consistent (augment F)
  PNP_position : dimPos PNP = 1 - 1
  flow_decreases_entropy : ∀ F d, consistent F →
    |pos (augment F) - dimPos d| ^ 2 ≤ |pos F - dimPos d| ^ 2

/-- The `godelian_space.v` axioms make **every** formal system inconsistent: augmentation must
  raise the position (`augment_stronger`) yet not raise the distance to the P-vs-NP position
  `0` (`flow_decreases_entropy`). So the file's `consistent F → …` theorems
  (`iterate_increases_position`, `native_cannot_solve`, `millennium_requires_external_system`,
  `self_unsolvability`, `proof_requires_new_system`) are all vacuous.
  ORACLE: 00-foundations/godelian_space.v : flow_decreases_entropy -/
theorem GodelianSpaceAxioms.not_consistent {Sys D : Type*} (A : GodelianSpaceAxioms Sys D)
    (F : Sys) : ¬ A.consistent F := fun hF => by
  have h1 := A.augment_stronger F hF
  have h2 := A.flow_decreases_entropy F A.PNP hF
  have h0 := (A.position_bounds F).1
  rw [A.PNP_position, sub_self, sub_zero, sub_zero, sq_abs, sq_abs] at h2
  nlinarith

/-! ## `CollapseStability.v` -/

/-- ORACLE: 00-foundations/CollapseStability.v : consistent_no_false, F_C_collapses, c_RH --
  verbatim (the premise of `F_C_collapses` is `∃ c : CollapsePoint, True`, which `c_RH`
  discharges). -/
structure CollapseStabilityAxioms (Sys Pt : Type*) where
  collapse_provable : Sys → Prop → Prop
  consistent : Sys → Prop
  F_C : Sys
  c_RH : Pt
  consistent_no_false : ∀ F, consistent F → ¬ collapse_provable F False
  F_C_collapses : ∀ P : Prop, (∃ _ : Pt, True) → collapse_provable F_C P

/-- `F_C` proves every proposition, so it is not consistent: every theorem of
  `CollapseStability.v` assuming `consistent F_C` (`perturbation_1_stable`,
  `perturbation_2_stable`, `perturbation_3_stable`, `collapse_fixed_point_is_stable`) is vacuous.
  ORACLE: 00-foundations/CollapseStability.v : F_C_collapses -/
theorem CollapseStabilityAxioms.not_consistent_F_C {Sys Pt : Type*}
    (A : CollapseStabilityAxioms Sys Pt) : ¬ A.consistent A.F_C := fun h =>
  A.consistent_no_false _ h (A.F_C_collapses False ⟨A.c_RH, trivial⟩)

/-! ## `collapse_axiom.v` -/

/-- ORACLE: 00-foundations/collapse_axiom.v : collapse_proves_limits,
  collapse_godel_fixed_point, collapse_godel_is_fixedpoint, collapse_axiom -- the four
  interacting axioms. `collapse_proves_limits`'s ε-premise has body `True`, so it is
  `(∃ Q, proves F Q) → collapse_proves F P`; `collapse_godel_is_fixedpoint` together with
  `collapse_axiom` (and the parameter `RH_collapse`) give `contains F → G F`. -/
structure CollapseAxioms (Sys : Type*) where
  contains : Sys → Prop
  proves : Sys → Prop → Prop
  collapse_proves : Sys → Prop → Prop
  G : Sys → Prop
  collapse_proves_limits : ∀ F (P : Prop), (∃ Q, proves F Q) → collapse_proves F P
  collapse_godel_fixed_point : ∀ F, G F ↔ ¬ collapse_proves F (G F)
  godel_of_contains : ∀ F, contains F → G F

/-- A collapse-founded system proves nothing at all. With the Admitted
  `collapse_system_proves_godel` (`:347`) no system is collapse-founded, so `:347`, `:426`,
  `:524`, `:631` are vacuous. ORACLE: 00-foundations/collapse_axiom.v : collapse_proves_limits -/
theorem CollapseAxioms.proves_nothing {Sys : Type*} (A : CollapseAxioms Sys) (F : Sys)
    (hF : A.contains F) (Q : Prop) : ¬ A.proves F Q := fun hQ =>
  (A.collapse_godel_fixed_point F).1 (A.godel_of_contains F hF)
    (A.collapse_proves_limits F _ ⟨Q, hQ⟩)

/-- ORACLE: 00-foundations/collapse_axiom.v : collapse_system_proves_godel -- with this
  Admitted lemma added, no system contains the collapse axiom. -/
theorem CollapseAxioms.not_contains {Sys : Type*} (A : CollapseAxioms Sys)
    (proves_godel : ∀ F, A.contains F → A.collapse_proves F (A.G F)) (F : Sys) :
    ¬ A.contains F := fun hF =>
  (A.collapse_godel_fixed_point F).1 (A.godel_of_contains F hF) (proves_godel F hF)

/-! ## `ObserverInstability.v` -- a concrete record, so the axioms are refutable -/

/-- ORACLE: 00-foundations/ObserverInstability.v : FormalSystem, verbatim. -/
structure FS where
  domain : ℕ → Prop
  kernel : ℕ → Prop

namespace FS

/-- ORACLE: ObserverInstability.v : is_fixed_point, verbatim. -/
def IsFixedPoint (F : FS) : Prop := ∀ p, ¬ F.kernel p
/-- ORACLE: ObserverInstability.v : has_kernel, verbatim. -/
def HasKernel (F : FS) : Prop := ∃ p, F.kernel p
/-- ORACLE: ObserverInstability.v : observer_stable, verbatim. -/
def ObserverStable (F : FS) : Prop := F.IsFixedPoint ∧ ∀ p, F.domain p
/-- ORACLE: ObserverInstability.v : at_observer_boundary, verbatim. -/
def AtBoundary (F : FS) : Prop := F.HasKernel ∧ (∃ p, F.domain p) ∧ ¬ F.IsFixedPoint
/-- ORACLE: ObserverInstability.v : perturb_toward_cause, verbatim. -/
def perturbCause (F : FS) (p : ℕ) : FS := ⟨fun q => F.domain q ∨ q = p, fun q => F.kernel q ∧ q ≠ p⟩
/-- ORACLE: ObserverInstability.v : perturb_toward_effect, verbatim. -/
def perturbEffect (F : FS) (p : ℕ) : FS := ⟨F.domain, fun q => F.kernel q ∧ q ≠ p⟩

/-- Full domain, kernel `{0, 1}`: an observer boundary. -/
def F1 : FS := ⟨fun _ => True, fun q => q = 0 ∨ q = 1⟩
/-- Full domain, kernel `{0}`. -/
def F0 : FS := ⟨fun _ => True, fun q => q = 0⟩

theorem F1_boundary : F1.AtBoundary :=
  ⟨⟨0, Or.inl rfl⟩, ⟨0, trivial⟩, fun h => h 0 (Or.inl rfl)⟩
theorem F0_boundary : F0.AtBoundary := ⟨⟨0, rfl⟩, ⟨0, trivial⟩, fun h => h 0 rfl⟩

end FS

open FS in
/-- ORACLE: 00-foundations/ObserverInstability.v : cause_perturbation_loses_observer -- the
  axiom (`at_observer_boundary F → kernel F p → ¬ has_kernel (perturb_toward_cause F p)`, its
  second conjunct) is false: removing `0` from the kernel `{0, 1}` leaves `1`. -/
theorem cause_perturbation_false :
    ¬ ∀ (F : FS) (p : ℕ), F.AtBoundary → F.kernel p → ¬ (F.perturbCause p).HasKernel :=
  fun h => h F1 0 F1_boundary (Or.inl rfl) ⟨1, Or.inr rfl, by decide⟩

open FS in
/-- ORACLE: 00-foundations/ObserverInstability.v : effect_perturbation_loses_observer -- its
  second conjunct `is_fixed_point (perturb_toward_effect F p)` is false on the same system. -/
theorem effect_perturbation_false :
    ¬ ∀ (F : FS) (p : ℕ), F.AtBoundary → F.kernel p → (F.perturbEffect p).IsFixedPoint :=
  fun h => h F1 0 F1_boundary (Or.inl rfl) 1 ⟨Or.inr rfl, by decide⟩

open FS in
/-- ORACLE: 00-foundations/ObserverInstability.v : self_observation_fails -- false: perturbing
  `F0` (kernel `{0}`) toward the cause at `0` empties the kernel with full domain, a stable
  observer. -/
theorem self_observation_false :
    ¬ ∀ F : FS, F.AtBoundary → ¬ (F.perturbCause 0).ObserverStable :=
  fun h => h F0 F0_boundary ⟨fun _ ⟨h0, hne⟩ => hne h0, fun _ => Or.inl trivial⟩

/-- The honest form of what the perturbation axioms gesture at: removing `p` from a kernel
  empties it iff the kernel was contained in `{p}`. -/
theorem kernel_erase_empty_iff (K : ℕ → Prop) (p : ℕ) :
    (¬ ∃ q, K q ∧ q ≠ p) ↔ ∀ q, K q → q = p := by
  constructor
  · intro h q hq; by_contra hne; exact h ⟨q, hq, hne⟩
  · rintro h ⟨q, hq, hne⟩; exact hne (h q hq)

/-! ## `PhilosopherGap.v` -/

/-- ORACLE: 00-foundations/PhilosopherGap.v : godel_gap_approached_by_philosopher -- "every
  gap value in `(0, 1/3)` is approached by `F_gap n = 1/(n+1)`, `n ≥ 3`" is false: for `n ≥ 3`,
  `1/(n+1) ≤ 1/4`, which stays `1/20` away from `3/10`. -/
theorem godel_gap_approached_false :
    ¬ ∀ g : ℝ, 0 < g → g < 1 / 3 → ∀ ε : ℝ, ε > 0 →
      ∃ n : ℕ, 3 ≤ n ∧ |1 / ((n : ℝ) + 1) - g| < ε := by
  intro h
  obtain ⟨n, hn, habs⟩ := h (3 / 10) (by norm_num) (by norm_num) (1 / 100) (by norm_num)
  have hn' : (4 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn'
  have := (abs_lt.1 habs).1
  linarith

end TDLean.Foundations.AxiomSets
