import TDLean.Symbols.CoqCover10
import TDLean.Symbols.CoqCover34
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): Symbols

Counterparts over `TDLean.Core.QRat` of the A3 rows of `Symbols` (statements over `ℚ` whose
`1 / 2`, `1 − s`, ... use core `Rat` arithmetic, hence `Classical.choice`). Each `…_constructive`
is within `[propext, Quot.sound]`; each `…_of_constructive` recovers the original statement
through `TDLean.NumberTheory.QRatBridge` (and uses choice, as the original does).
-/

set_option linter.unnecessarySimpa false

namespace TDLean.Symbols.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge

/-! ## `Line.half_step_uniquely_determined` -/

theorem half_step_uniquely_determined_constructive (s₁ s₂ s₃ s₄ s₅ : QRat)
    (h₁ : s₁ = 1 - s₁) (h₂ : s₂ + s₂ = 1) (h₃ : s₃ = (0 + 1) / 2) (h₄ : s₄ = (0 + 1) / 2)
    (h₅ : 2 * s₅ - 1 = 0) :
    s₁ = s₂ ∧ s₂ = s₃ ∧ s₃ = s₄ ∧ s₄ = s₅ ∧ s₅ = 1 / 2 := by
  have e1 := QRat.eq_half_of_eq_one_sub h₁
  have e2 := QRat.eq_half_of_add_self h₂
  have e3 : s₃ = 1 / 2 := by rw [h₃]; decide
  have e4 : s₄ = 1 / 2 := by rw [h₄]; decide
  have e5 := QRat.eq_half_of_two_mul_sub_one h₅
  exact ⟨e1.trans e2.symm, e2.trans e3.symm, e3.trans e4.symm, e4.trans e5.symm, e5⟩

theorem half_step_uniquely_determined_of_constructive (s₁ s₂ s₃ s₄ s₅ : ℚ)
    (h₁ : s₁ = 1 - s₁) (h₂ : s₂ + s₂ = 1) (h₃ : s₃ = (0 + 1) / 2) (h₄ : s₄ = (0 + 1) / 2)
    (h₅ : 2 * s₅ - 1 = 0) :
    s₁ = s₂ ∧ s₂ = s₃ ∧ s₃ = s₄ ∧ s₄ = s₅ ∧ s₅ = 1 / 2 := by
  have h := half_step_uniquely_determined_constructive (ofRat s₁) (ofRat s₂) (ofRat s₃)
    (ofRat s₄) (ofRat s₅) (by simpa using congrArg ofRat h₁) (by simpa using congrArg ofRat h₂)
    (by simpa using congrArg ofRat h₃) (by simpa using congrArg ofRat h₄)
    (by simpa using congrArg ofRat h₅)
  refine ⟨ofRat_injective h.1, ofRat_injective h.2.1, ofRat_injective h.2.2.1,
    ofRat_injective h.2.2.2.1, ofRat_injective (by simpa using h.2.2.2.2)⟩

/-! ## `CoqCover10.InfoSystem` (`HalfBakedKernel.v`) -/

section InfoSystem

open TDLean.Symbols.CoqCover10 (InfoSystem)
open TDLean.Symbols.CoqCover10.InfoSystem

/-- `witnesses_half_step` over `QRat`. -/
def WitnessesHalfStepQ (F : InfoSystem) (d : ℕ → QRat) (p : ℕ) : Prop :=
  F.kernel p ∧ d p = 1 - d p

/-- `reflection_symmetric` over `QRat`. -/
def ReflectionSymmetricQ (F : InfoSystem) (d : ℕ → QRat) : Prop :=
  ∃ p, F.kernel p ∧ d p = 1 - d p

theorem witness_is_at_half_constructive (F : InfoSystem) (d : ℕ → QRat) (p : ℕ)
    (h : WitnessesHalfStepQ F d p) : d p = 1 / 2 := QRat.eq_half_of_eq_one_sub h.2

theorem half_step_baked_in_constructive (F : InfoSystem) (d : ℕ → QRat)
    (h : ReflectionSymmetricQ F d) : ∃ p, F.kernel p ∧ d p = 1 / 2 := by
  obtain ⟨p, hk, he⟩ := h
  exact ⟨p, hk, QRat.eq_half_of_eq_one_sub he⟩

theorem half_step_until_kernel_empty_constructive (F : InfoSystem) (d : ℕ → QRat) :
    F.KernelEmpty ∨ (ReflectionSymmetricQ F d → ∃ p, F.kernel p ∧ d p = 1 / 2) :=
  Or.inr (half_step_baked_in_constructive F d)

theorem half_step_dichotomy_constructive (F0 : InfoSystem) (d : ℕ → QRat) :
    (∀ p, ¬ (towerLimit F0).kernel p) ∧ (∀ p, ¬ WitnessesHalfStepQ (towerLimit F0) d p) :=
  ⟨fun _ h => h, fun _ h => h.1⟩

theorem witnessesHalfStep_ofRat {F : InfoSystem} {d : ℕ → ℚ} {p : ℕ}
    (h : F.WitnessesHalfStep d p) : WitnessesHalfStepQ F (fun n => ofRat (d n)) p :=
  ⟨h.1, by simpa using congrArg ofRat h.2⟩

theorem witness_is_at_half_of_constructive (F : InfoSystem) (d : ℕ → ℚ) (p : ℕ)
    (h : F.WitnessesHalfStep d p) : d p = 1 / 2 :=
  ofRat_injective (by simpa using witness_is_at_half_constructive F _ p (witnessesHalfStep_ofRat h))

theorem half_step_baked_in_of_constructive (F : InfoSystem) (d : ℕ → ℚ)
    (h : F.ReflectionSymmetric d) : ∃ p, F.kernel p ∧ d p = 1 / 2 := by
  obtain ⟨p, hk, he⟩ := h
  exact ⟨p, hk, witness_is_at_half_of_constructive F d p ⟨hk, he⟩⟩

theorem half_step_until_kernel_empty_of_constructive (F : InfoSystem) (d : ℕ → ℚ) :
    F.KernelEmpty ∨ (F.ReflectionSymmetric d → ∃ p, F.kernel p ∧ d p = 1 / 2) :=
  Or.inr (half_step_baked_in_of_constructive F d)

theorem half_step_dichotomy_of_constructive (F0 : InfoSystem) (d : ℕ → ℚ) :
    (∀ p, ¬ (towerLimit F0).kernel p) ∧ (∀ p, ¬ (towerLimit F0).WitnessesHalfStep d p) :=
  ⟨(half_step_dichotomy_constructive F0 (fun n => ofRat (d n))).1, fun p h =>
    (half_step_dichotomy_constructive F0 (fun n => ofRat (d n))).2 p (witnessesHalfStep_ofRat h)⟩

end InfoSystem

/-! ## `CoqCover10` (`HalfStepRecovery.v`) -/

theorem halfStepRecovery_literals_constructive :
    (1 / 2 : QRat) = 1 - 1 / 2 ∧ (45 / 90 : QRat) = 1 / 2 ∧ ((0 + 1) / 2 : QRat) = 1 / 2 := by
  decide

theorem halfStepRecovery_literals_of_constructive :
    (1 / 2 : ℚ) = 1 - 1 / 2 ∧ (45 / 90 : ℚ) = 1 / 2 ∧ ((0 + 1) / 2 : ℚ) = 1 / 2 := by
  have h := halfStepRecovery_literals_constructive
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg toRat h.1
  · simpa using congrArg toRat h.2.1
  · simpa using congrArg toRat h.2.2

theorem self_inverse_step_constructive (x : QRat) (h : x + x = 1) : x = 1 / 2 :=
  QRat.eq_half_of_add_self h

theorem self_inverse_step_of_constructive (x : ℚ) (h : x + x = 1) : x = 1 / 2 :=
  ofRat_injective (by
    simpa using self_inverse_step_constructive _ (by simpa using congrArg ofRat h))

theorem spectral_zero_constructive (x : QRat) (h : 2 * x - 1 = 0) : x = 1 / 2 :=
  QRat.eq_half_of_two_mul_sub_one h

theorem spectral_zero_of_constructive (x : ℚ) (h : 2 * x - 1 = 0) : x = 1 / 2 :=
  ofRat_injective (by simpa using spectral_zero_constructive _ (by simpa using congrArg ofRat h))

theorem half_step_unique_constructive (s t : QRat) (hs : s = 1 - s) (ht : t = 1 - t) : s = t :=
  (QRat.eq_half_of_eq_one_sub hs).trans (QRat.eq_half_of_eq_one_sub ht).symm

theorem half_step_unique_of_constructive (s t : ℚ) (hs : s = 1 - s) (ht : t = 1 - t) : s = t :=
  ofRat_injective (half_step_unique_constructive _ _ (by simpa using congrArg ofRat hs)
    (by simpa using congrArg ofRat ht))

theorem bisector_of_axes_constructive (a b : QRat) (ha : a = 0) (hb : b = 1) :
    (a + b) / 2 = 1 / 2 := by
  subst ha hb; decide

theorem bisector_of_axes_of_constructive (a b : ℚ) (ha : a = 0) (hb : b = 1) :
    (a + b) / 2 = 1 / 2 := by
  have h := bisector_of_axes_constructive (ofRat a) (ofRat b) (by rw [ha]; rfl) (by rw [hb]; rfl)
  simpa using congrArg toRat h

/-! ## `CoqCover34.fixed_block` (`three_proofs.v`) -/

section FixedBlock

open TDLean.Symbols.CoqCover34

/-- `reflect` over `QRat`. -/
def reflectQ (s : QRat) : QRat := 1 - s

/-- `is_fixed` over `QRat`. -/
def is_fixedQ (s : QRat) : Prop := s = reflectQ s

theorem fixed_block_constructive :
    (∀ p, T p = p ↔ on_diagonal p) ∧
    (∀ p, ¬ on_diagonal p → T p ≠ p) ∧
    on_diagonal ⟨0, 0⟩ ∧
    (∀ p (k : ℕ), k > 0 → (on_rational_diagonal p k k ↔ on_diagonal p)) ∧
    (∀ k : ℕ, on_rational_diagonal (centre (2 * k) (2 * k)) (2 * k) (2 * k)) ∧
    (∀ s : QRat, s = 1 - s → s = 1 / 2) ∧
    is_fixedQ (1 / 2) ∧
    (∀ s : QRat, s ≠ 1 / 2 → ¬ is_fixedQ s) ∧
    (∀ r, on_halfstep (encode r 1)) ∧
    (∀ r, ¬ on_halfstep (encode r 0)) ∧
    (∀ p, T (T p) = p) ∧
    (∀ s t : QRat, is_fixedQ s → is_fixedQ t → s = t) := by
  have hdiag : ∀ p, T p = p ↔ on_diagonal p := by
    rintro ⟨y, x⟩
    simp only [T, on_diagonal, TriadicPoint.mk.injEq]
    exact ⟨fun h => h.2, fun h => ⟨h.symm, h⟩⟩
  have hfix : ∀ s : QRat, s = 1 - s → s = 1 / 2 := fun s h => QRat.eq_half_of_eq_one_sub h
  refine ⟨hdiag, fun p h e => h ((hdiag p).1 e), rfl, fun p k hk => ?_, fun k => rfl, hfix,
    (show (1 / 2 : QRat) = 1 - 1 / 2 by decide), fun s hs hf => hs (hfix s hf),
    fun r => by simp only [on_halfstep, encode]; omega,
    fun r => by simp only [on_halfstep, encode]; omega, fun _ => rfl,
    fun s t hs ht => by rw [hfix s hs, hfix t ht]⟩
  simp only [on_rational_diagonal, on_diagonal]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hk h, fun h => by rw [h]⟩

theorem is_fixed_iff_ofRat (s : ℚ) : is_fixed s ↔ is_fixedQ (ofRat s) := by
  unfold is_fixed reflect is_fixedQ reflectQ
  constructor
  · intro h; simpa using congrArg ofRat h
  · intro h; exact ofRat_injective (by simpa using h)

theorem fixed_block_of_constructive :
    (∀ p, T p = p ↔ on_diagonal p) ∧
    (∀ p, ¬ on_diagonal p → T p ≠ p) ∧
    on_diagonal ⟨0, 0⟩ ∧
    (∀ p (k : ℕ), k > 0 → (on_rational_diagonal p k k ↔ on_diagonal p)) ∧
    (∀ k : ℕ, on_rational_diagonal (centre (2 * k) (2 * k)) (2 * k) (2 * k)) ∧
    (∀ s : ℚ, s = 1 - s → s = 1 / 2) ∧
    is_fixed (1 / 2) ∧
    (∀ s : ℚ, s ≠ 1 / 2 → ¬ is_fixed s) ∧
    (∀ r, on_halfstep (encode r 1)) ∧
    (∀ r, ¬ on_halfstep (encode r 0)) ∧
    (∀ p, T (T p) = p) ∧
    (∀ s t : ℚ, is_fixed s → is_fixed t → s = t) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := fixed_block_constructive
  have hfix : ∀ s : ℚ, s = 1 - s → s = 1 / 2 := fun s h =>
    ofRat_injective (by simpa using h6 (ofRat s) (by simpa using congrArg ofRat h))
  refine ⟨h1, h2, h3, h4, h5, hfix, (is_fixed_iff_ofRat _).2 (by simpa using h7),
    fun s hs hf => hs (hfix s hf), h9, h10, h11, fun s t hs ht => ofRat_injective
      (h12 _ _ ((is_fixed_iff_ofRat s).1 hs) ((is_fixed_iff_ofRat t).1 ht))⟩

end FixedBlock

end TDLean.Symbols.ConstructiveQ
