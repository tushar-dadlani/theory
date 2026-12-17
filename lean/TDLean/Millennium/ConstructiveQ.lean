import TDLean.Millennium.CoqCover1
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): Millennium

Counterpart over `TDLean.Core.QRat` of `CoqCover1.eulerZeta_facts` (`EulerZeta.v`), within
`[propext, Quot.sound]`, and `eulerZeta_facts_of_constructive`, the original statement through
`TDLean.NumberTheory.QRatBridge`. (The other Millennium A3 row, `BSD.W32_model`, is about a
Weierstrass curve over Mathlib's `ℚ` and is not ported; see `docs/constructive/step5_A3.tsv`.)
-/

set_option linter.unnecessarySimpa false

namespace TDLean.Millennium.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge
open TDLean.Millennium.TowerCollapse TDLean.Millennium.CoqCover1

theorem eulerZeta_facts_constructive :
    (∀ p : ℕ, p > 0 → p = 0 ∨ p > 0) ∧
    (∀ p, ¬ (towerLimit zetaEulerF0).kernel p) ∧
    (∀ p, (towerLimit zetaEulerF0).domain p) ∧
    (∀ s : QRat, s = 1 - s → s = 1 / 2) ∧
    (∀ F₀ p, ((towerLimit F₀).domain p ∨ ¬ (towerLimit F₀).domain p) →
      ¬ (towerLimit F₀).kernel p) :=
  ⟨fun _ h => Or.inr h, fun _ h => h, fun _ => ⟨0, trivial⟩,
    fun _ h => QRat.eq_half_of_eq_one_sub h, fun _ _ _ h => h⟩

theorem eulerZeta_facts_of_constructive :
    (∀ p : ℕ, p > 0 → p = 0 ∨ p > 0) ∧
    (∀ p, ¬ (towerLimit zetaEulerF0).kernel p) ∧
    (∀ p, (towerLimit zetaEulerF0).domain p) ∧
    (∀ s : ℚ, s = 1 - s → s = 1 / 2) ∧
    (∀ F₀ p, ((towerLimit F₀).domain p ∨ ¬ (towerLimit F₀).domain p) →
      ¬ (towerLimit F₀).kernel p) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := eulerZeta_facts_constructive
  refine ⟨h1, h2, h3, fun s h => ofRat_injective ?_, h5⟩
  have := h4 (ofRat s) (by simpa using congrArg ofRat h)
  simpa using this

end TDLean.Millennium.ConstructiveQ
