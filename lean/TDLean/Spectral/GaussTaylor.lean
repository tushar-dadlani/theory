/-
  TDLean.Spectral.GaussTaylor

  ORACLE: spectral-theory/GaussTaylor.v

  WHAT IS PROVED.
  * `sin` is 1-Lipschitz: `|sin u - sin v| ≤ |u - v|` (`sin_lipschitz`; this is mathlib's
    `Real.abs_sin_sub_sin_le`).
  * `z ↦ z * b` has derivative `b` (`deriv_lin`).
  * The second-order Taylor remainder of `cos`:
    `|cos (a + h) - cos a + h sin a| ≤ h²` (`cos_taylor_bound`), by the mean value
    inequality (`Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`) applied to
    `r s = cos (a + s) - cos a + s sin a`, whose derivative `sin a - sin (a + s)` is bounded
    by `|s| ≤ |h|` on `[0, h]`.

  FINDINGS. All three Rocq results are true as stated. `cos_taylor_bound` is not sharp
  (the Taylor constant is `1/2`); the weaker `h²` is what the Rocq file needs downstream and
  is what is proved here.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

namespace TDLean.Spectral.GaussTaylor

open Real Set

/-- ORACLE: spectral-theory/GaussTaylor.v : sin_lipschitz.
`|sin u - sin v| ≤ |u - v|`; mathlib `Real.abs_sin_sub_sin_le`. -/
theorem sin_lipschitz (u v : ℝ) : |Real.sin u - Real.sin v| ≤ |u - v| :=
  Real.abs_sin_sub_sin_le u v

/-- ORACLE: spectral-theory/GaussTaylor.v : deriv_lin.
`z ↦ z * b` has derivative `b` at every point. -/
theorem deriv_lin (b x : ℝ) : HasDerivAt (fun z => z * b) b x := by
  simpa using (hasDerivAt_id x).mul_const b

/-- The remainder `r s = cos (a + s) - cos a + s sin a` has derivative `sin a - sin (a + s)`. -/
theorem hasDerivAt_rem (a s : ℝ) :
    HasDerivAt (fun s => Real.cos (a + s) - Real.cos a + s * Real.sin a)
      (-Real.sin (a + s) + Real.sin a) s := by
  have h1 : HasDerivAt (fun s => Real.cos (a + s)) (-Real.sin (a + s)) s := by
    simpa using (Real.hasDerivAt_cos (a + s)).comp s ((hasDerivAt_id s).const_add a)
  exact (h1.sub_const _).add (deriv_lin _ s)

/-- ORACLE: spectral-theory/GaussTaylor.v : cos_taylor_bound.
`|cos (a + h) - cos a + h sin a| ≤ h²`. -/
theorem cos_taylor_bound (a h : ℝ) :
    |Real.cos (a + h) - Real.cos a + h * Real.sin a| ≤ h ^ 2 := by
  set r : ℝ → ℝ := fun s => Real.cos (a + s) - Real.cos a + s * Real.sin a with hr
  have hr0 : r 0 = 0 := by simp [hr]
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (f := r)
    (f' := fun s => -Real.sin (a + s) + Real.sin a) (s := uIcc 0 h) (C := |h|)
    (fun s _ => (hasDerivAt_rem a s).hasDerivWithinAt)
    (fun s hs => by
      have hs' : |s| ≤ |h| := by
        rcases le_total 0 h with h0 | h0
        · rw [uIcc_of_le h0] at hs
          rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2
        · rw [uIcc_of_ge h0] at hs
          rw [abs_of_nonpos hs.2, abs_of_nonpos h0]; linarith [hs.1]
      have := sin_lipschitz a (a + s)
      simp only [Real.norm_eq_abs]
      rw [show -Real.sin (a + s) + Real.sin a = Real.sin a - Real.sin (a + s) by ring]
      calc _ ≤ |a - (a + s)| := this
        _ = |s| := by rw [show a - (a + s) = -s by ring, abs_neg]
        _ ≤ |h| := hs')
    (convex_uIcc 0 h) left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, hr0, sub_zero] at key
  calc |r h| ≤ |h| * |h| := key
    _ = h ^ 2 := by rw [← abs_mul, ← sq, abs_of_nonneg (sq_nonneg h)]

end TDLean.Spectral.GaussTaylor
