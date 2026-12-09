import TDLean.Audit.RVZDivPolyTorsion
import TDLean.Millennium.RVZEds1

/-!
# Route T, M3, T4b bridge: Mathlib's division polynomials of `Y² = X³ − 432` at `(12, −36)`

`E1 : Y² = X³ − 432` over `ℤ` (`a₆ = −432`). At the 3-torsion point `P = (12, −36)`:

* `E1_ψ_evalEval : ψₙ(12, −36) = normEDS (−72) 0 (−72⁴) n` (Mathlib's `ψ` is `normEDS ψ₂ Ψ₃ preΨ₄`);
* `E1_ψ_eq_edsF : ψₙ(12, −36) = edsF n` for `n : ℕ` (via the choice-free `RVZEds.eds_unique`);
* `E1_preΨ_odd : preΨₙ(12) = edsF n` for odd `n` (the univariate `ψ_n(12)`);
* `E1_preΨ_pm : 3 ∤ n`, `n` odd `⇒ preΨₙ(12) = ±72^{(n² − 1)/3}`, and `E1_preΨ_p19 … p433`
  (`= +72^{(p² − 1)/3}`).

Also `E1_three_torsion : 3 • (12, −36) = 0` over `ℚ` (from T4a, `zsmul_some_eq_zero_iff`).
Classical (Audit tier).
-/

namespace TDLean.Audit.RVZEdsBridge

open Polynomial WeierstrassCurve TDLean.Millennium.RVZEds

open scoped Polynomial.Bivariate

/-- `E₁ : Y² = X³ − 432`. -/
def E1 : WeierstrassCurve ℤ := ⟨0, 0, 0, 0, -432⟩

lemma E1_equation : E1.toAffine.Equation 12 (-36) := by
  rw [Affine.equation_iff]; simp only [E1]; norm_num

lemma E1_ψ₂ : E1.ψ₂.evalEval 12 (-36) = -72 := by
  simp [ψ₂, Affine.polynomialY, E1, evalEval]

lemma E1_Ψ₃ : E1.Ψ₃.eval 12 = 0 := by
  simp [Ψ₃, E1, b₂, b₄, b₆, b₈]

lemma E1_preΨ₄ : E1.preΨ₄.eval 12 = -72 ^ 4 := by
  simp [preΨ₄, E1, b₂, b₄, b₆, b₈]

/-- `ψₙ(12, −36)` is the normalised EDS with `b = −72`, `c = 0`, `d = −72⁴`. -/
theorem E1_ψ_evalEval (n : ℤ) :
    (E1.ψ n).evalEval 12 (-36) = normEDS (-72 : ℤ) 0 (-72 ^ 4) n := by
  rw [← coe_evalEvalRingHom, WeierstrassCurve.ψ, map_normEDS]
  simp only [coe_evalEvalRingHom, evalEval_C, E1_ψ₂, E1_Ψ₃, E1_preΨ₄]

/-- The ℕ-indexed normalised EDS satisfies the hypotheses of `eds_unique`. -/
theorem normEDS_E1_eq_edsF (n : ℕ) : normEDS (-72 : ℤ) 0 (-72 ^ 4) n = edsF n := by
  refine eds_unique (fun n : ℕ => normEDS (-72 : ℤ) 0 (-72 ^ 4) (n : ℤ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ n
  · simp
  · simp
  · simp
  · simp
  · simp only [Nat.cast_ofNat, normEDS_four]; norm_num
  · intro m
    have h := normEDS_odd (-72 : ℤ) 0 (-72 ^ 4) ((m : ℤ) + 1)
    rw [show 2 * ((m : ℤ) + 1) + 1 = ((2 * m + 3 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 1 + 2 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 1 - 1 = ((m : ℕ) : ℤ) by ring,
      show (m : ℤ) + 1 + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at h
    exact h
  · intro m
    have h := normEDS_even (-72 : ℤ) 0 (-72 ^ 4) ((m : ℤ) + 2)
    rw [show 2 * ((m : ℤ) + 2) = ((2 * m + 4 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 2 - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 2 + 2 = ((m + 4 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 2 - 2 = ((m : ℕ) : ℤ) by ring,
      show (m : ℤ) + 2 + 1 = ((m + 3 : ℕ) : ℤ) by push_cast; ring,
      show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring] at h
    exact h

/-- **T4b bridge.** `ψₙ(12, −36) = W_n = χ₃(n)·72^{(n² − 1)/3}` for `n : ℕ`. -/
theorem E1_ψ_eq_edsF (n : ℕ) : (E1.ψ n).evalEval 12 (-36) = edsF n := by
  rw [E1_ψ_evalEval, normEDS_E1_eq_edsF]

/-- **T4b bridge, univariate.** For odd `n`, `preΨₙ(12) = W_n`. -/
theorem E1_preΨ_odd (m : ℕ) : (E1.preΨ ((2 * m + 1 : ℕ) : ℤ)).eval 12 = edsF (2 * m + 1) := by
  rw [← E1_ψ_eq_edsF, E1.evalEval_eq_of_mk_eq E1_equation (Affine.CoordinateRing.mk_ψ E1 _),
    Ψ_ofNat, preΨ_ofNat, if_neg (Nat.not_even_two_mul_add_one m), mul_one, evalEval_C]

/-- **T4b.** For odd `n` with `3 ∤ n`: `preΨₙ(12) = ±72^{(n² − 1)/3}`. -/
theorem E1_preΨ_pm (m : ℕ) (h3 : (2 * m + 1) % 3 ≠ 0) :
    (E1.preΨ ((2 * m + 1 : ℕ) : ℤ)).eval 12 = 72 ^ (((2 * m + 1) * (2 * m + 1) - 1) / 3) ∨
      (E1.preΨ ((2 * m + 1 : ℕ) : ℤ)).eval 12 = -72 ^ (((2 * m + 1) * (2 * m + 1) - 1) / 3) := by
  rw [E1_preΨ_odd]; exact edsF_pm h3

theorem E1_preΨ_p19 : (E1.preΨ 19).eval 12 = 72 ^ 120 := by
  have := E1_preΨ_odd 9; rw [edsF_p19] at this; exact this
theorem E1_preΨ_p37 : (E1.preΨ 37).eval 12 = 72 ^ 456 := by
  have := E1_preΨ_odd 18; rw [edsF_p37] at this; exact this
theorem E1_preΨ_p127 : (E1.preΨ 127).eval 12 = 72 ^ 5376 := by
  have := E1_preΨ_odd 63; rw [edsF_p127] at this; exact this
theorem E1_preΨ_p163 : (E1.preΨ 163).eval 12 = 72 ^ 8856 := by
  have := E1_preΨ_odd 81; rw [edsF_p163] at this; exact this
theorem E1_preΨ_p271 : (E1.preΨ 271).eval 12 = 72 ^ 24480 := by
  have := E1_preΨ_odd 135; rw [edsF_p271] at this; exact this
theorem E1_preΨ_p379 : (E1.preΨ 379).eval 12 = 72 ^ 47880 := by
  have := E1_preΨ_odd 189; rw [edsF_p379] at this; exact this
theorem E1_preΨ_p397 : (E1.preΨ 397).eval 12 = 72 ^ 52536 := by
  have := E1_preΨ_odd 198; rw [edsF_p397] at this; exact this
theorem E1_preΨ_p433 : (E1.preΨ 433).eval 12 = 72 ^ 62496 := by
  have := E1_preΨ_odd 216; rw [edsF_p433] at this; exact this

/-- Sanity check of T4a on this curve: `(12, −36)` is a 3-torsion point over `ℚ`. -/
theorem E1_three_torsion (h : (E1.baseChange ℚ).toAffine.Nonsingular 12 (-36)) :
    (3 : ℤ) • (Affine.Point.some 12 (-36) h) = 0 := by
  rw [zsmul_some_eq_zero_iff, ψ_three, evalEval_C]
  simp [Ψ₃, E1, b₂, b₄, b₆, b₈]
  norm_num

end TDLean.Audit.RVZEdsBridge

/-! Axioms. -/
#print axioms TDLean.Audit.RVZEdsBridge.E1_ψ_eq_edsF
#print axioms TDLean.Audit.RVZEdsBridge.E1_preΨ_pm
#print axioms TDLean.Audit.RVZEdsBridge.E1_preΨ_p433
#print axioms TDLean.Audit.RVZEdsBridge.E1_three_torsion
