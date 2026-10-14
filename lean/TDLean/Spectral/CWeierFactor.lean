/-
  TDLean.Spectral.CWeierFactor

  ORACLE: spectral-theory/CWeierFactor.v

  WHAT IS PROVED. The single Rocq result `weier_dev_le`, the estimate on the Weierstrass
  primary factor of genus 1, `E₁(-w) = (1 + w) e^{-w}`, at a free point `w`:
  `‖(1 + w) e^{-w} - 1‖ ≤ ‖w‖² (1 + 3 (1 + ‖w‖) e^{‖w‖})`.
  The proof is the Rocq one: `(1+w)e^{-w} - 1 = -w² + (1+w)·R`, `R = e^{-w} - 1 + w`, with
  the quadratic exp remainder `‖R‖ ≤ 3‖w‖² e^{‖w‖}` (`CexpRemainder.Cexpf_remainder`).

  MATHLIB IDENTIFICATIONS. `Cexpf = Complex.exp`, `Cmod = ‖·‖`. mathlib has no Weierstrass
  primary factors; `weierFactor1 w := (1 - w) e^{w}` is defined here (the classical
  `E₁(w)`), and `weier_dev_le` is `‖E₁(-w) - 1‖ ≤ …` (`weierFactor1_neg`).

  ADDED. The constant `3` is an artifact of the Rocq remainder; with mathlib's
  `‖e^h - 1 - h‖ ≤ ‖h‖² e^{‖h‖}` (`CexpRemainder.Cexpf_remainder_sharp`) the same algebra gives
  `‖(1+w)e^{-w} - 1‖ ≤ ‖w‖² (1 + (1 + ‖w‖) e^{‖w‖})` (`weier_dev_le_sharp`), and the
  consequence used for Hadamard products: for `‖w‖ ≤ 1`, `‖E₁(w) - 1‖ ≤ (1 + 2e)‖w‖²`
  (`weierFactor1_sub_one_le`).

  FINDINGS. True as stated; not vacuous. Axioms: the standard three.
-/
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.CexpFull

namespace TDLean.Spectral.CWeierFactor

open Complex

/-- The Weierstrass primary factor of genus `1`, `E₁(w) = (1 - w) e^{w}` (not in mathlib). -/
noncomputable def weierFactor1 (w : ℂ) : ℂ := (1 - w) * Complex.exp w

/-- The Rocq factor `(1 + w) e^{-w}` is `E₁(-w)`. -/
theorem weierFactor1_neg (w : ℂ) : weierFactor1 (-w) = (1 + w) * Complex.exp (-w) := by
  simp [weierFactor1, sub_neg_eq_add]

/-- The algebra: `(1+w)e^{-w} - 1 = -w² + (1+w)(e^{-w} - 1 + w)`. -/
theorem weier_identity (w : ℂ) :
    (1 + w) * Complex.exp (-w) - 1
      = -(w * w) + (1 + w) * (Complex.exp (-w) - 1 - (-w)) := by ring

/-- Generic form: any bound `B` on the remainder at `-w` gives `‖w‖² + (1+‖w‖)·B`. -/
theorem weier_dev_le_of (w : ℂ) (B : ℝ) (hB : ‖Complex.exp (-w) - 1 - (-w)‖ ≤ B) :
    ‖(1 + w) * Complex.exp (-w) - 1‖ ≤ ‖w‖ ^ 2 + (1 + ‖w‖) * B := by
  rw [weier_identity]
  have h1w : ‖1 + w‖ ≤ 1 + ‖w‖ := by
    calc ‖1 + w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_add_le _ _
      _ = 1 + ‖w‖ := by rw [norm_one]
  calc ‖-(w * w) + (1 + w) * (Complex.exp (-w) - 1 - -w)‖
      ≤ ‖-(w * w)‖ + ‖(1 + w) * (Complex.exp (-w) - 1 - -w)‖ := norm_add_le _ _
    _ = ‖w‖ ^ 2 + ‖1 + w‖ * ‖Complex.exp (-w) - 1 - -w‖ := by
        rw [norm_neg, norm_mul, norm_mul, sq]
    _ ≤ ‖w‖ ^ 2 + (1 + ‖w‖) * B := by
        gcongr

/-- ORACLE: spectral-theory/CWeierFactor.v : weier_dev_le.
    `‖(1 + w) e^{-w} - 1‖ ≤ ‖w‖² (1 + 3 (1 + ‖w‖) e^{‖w‖})` for every `w`. -/
theorem weier_dev_le (w : ℂ) :
    ‖(1 + w) * Complex.exp (-w) - 1‖ ≤ ‖w‖ ^ 2 * (1 + 3 * (1 + ‖w‖) * Real.exp ‖w‖) := by
  have h := CexpRemainder.Cexpf_remainder (-w)
  rw [norm_neg] at h
  have := weier_dev_le_of w _ h
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The sharp form: constant `1` instead of `3`. -/
theorem weier_dev_le_sharp (w : ℂ) :
    ‖(1 + w) * Complex.exp (-w) - 1‖ ≤ ‖w‖ ^ 2 * (1 + (1 + ‖w‖) * Real.exp ‖w‖) := by
  have h := CexpRemainder.Cexpf_remainder_sharp (-w)
  rw [norm_neg] at h
  have := weier_dev_le_of w _ h
  calc _ ≤ _ := this
    _ = _ := by ring

/-- In the language of primary factors: `‖E₁(w) - 1‖ ≤ (1 + 2e)‖w‖²` for `‖w‖ ≤ 1`. -/
theorem weierFactor1_sub_one_le (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖weierFactor1 w - 1‖ ≤ (1 + 2 * Real.exp 1) * ‖w‖ ^ 2 := by
  have h := weier_dev_le_sharp (-w)
  rw [neg_neg, norm_neg] at h
  have e : weierFactor1 w = (1 + -w) * Complex.exp w := by
    simp [weierFactor1, sub_eq_add_neg]
  rw [e]
  refine h.trans ?_
  have he : Real.exp ‖w‖ ≤ Real.exp 1 := Real.exp_le_exp.2 hw
  have : (1 + ‖w‖) * Real.exp ‖w‖ ≤ 2 * Real.exp 1 := by
    have h0 : 0 ≤ Real.exp ‖w‖ := (Real.exp_pos _).le
    nlinarith [norm_nonneg w]
  nlinarith [sq_nonneg ‖w‖]

end TDLean.Spectral.CWeierFactor
