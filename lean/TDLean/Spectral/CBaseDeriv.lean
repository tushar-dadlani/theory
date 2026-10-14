/-
  TDLean.Spectral.CBaseDeriv

  ORACLE: spectral-theory/CBaseDeriv.v

  What is proved. For the kernel `d2k w t = (ln t)² · Cpw t w` (Coq's `ln`, `Cpw` from
  CexpFull) and its claimed base derivative
  `dd2k w t = (2 ln t / t) · Cpw t w + (ln t)² · w · Cpw t (w - 1)`:
  `d/du (ln u)² = 2 ln t / t` at `t > 0` (`dln_sq`); the real and imaginary parts of `d2k w`
  have derivatives `Re (dd2k w t)`, `Im (dd2k w t)` at `t > 0` (`Re_d2k_deriv`,
  `Im_d2k_deriv`); and for `t ≥ 1`,
  `‖dd2k w t‖ ≤ (2 ln t + (ln t)² ‖w‖) · Rpower t (Re w - 1)` (`Cmod_dd2k`).

  mathlib identification. The two componentwise derivatives are the parts of one complex
  derivative `HasDerivAt (d2k w) (dd2k w t) t` (`d2k_hasDerivAt`). For `t > 0`,
  `d2k w t = (Real.log t)² · (t : ℂ) ^ w` (`d2k_eq_cpow`) and the derivative reads
  `HasDerivAt (fun u : ℝ ↦ (Real.log u : ℂ)^2 * (u : ℂ)^w)
     (2 log t / t · t^w + (log t)² · w · t^(w-1)) t` (`d2k_cpow_hasDerivAt`); the bound reads
  `‖·‖ ≤ (2 log t + (log t)² ‖w‖) · t ^ (Re w - 1)` (`Cmod_dd2k_rpow`).

  Findings. All results true as stated; the bound is an equality before the triangle
  inequality, so it is sharp only up to that step. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CPowBase

namespace TDLean.Spectral.CBaseDeriv

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CPowBase

/-- `ln = Real.log` near a positive point. -/
theorem ln_eventually {t : ℝ} (ht : 0 < t) : (fun u => ln u) =ᶠ[𝓝 t] Real.log :=
  (lt_mem_nhds ht).mono fun _ hu => ln_of_pos hu

/-- ORACLE: spectral-theory/CBaseDeriv.v : dln_sq. -/
theorem dln_sq (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => ln u * ln u) (2 * ln t * t⁻¹) t := by
  have hl : HasDerivAt (fun u => ln u) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq (ln_eventually ht)
  convert hl.mul hl using 1
  ring

/-- Transcription of `d2k`. -/
noncomputable def d2k (w : ℂ) (t : ℝ) : ℂ := ((ln t * ln t : ℝ) : ℂ) * Cpw t w

/-- Transcription of `dd2k`. -/
noncomputable def dd2k (w : ℂ) (t : ℝ) : ℂ :=
  ((2 * ln t * t⁻¹ : ℝ) : ℂ) * Cpw t w + ((ln t * ln t : ℝ) : ℂ) * (w * Cpw t (w - 1))

/-- The complex derivative behind `Re_d2k_deriv`, `Im_d2k_deriv`. -/
theorem d2k_hasDerivAt (w : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (d2k w) (dd2k w t) t := by
  have h1 := (dln_sq t ht).ofReal_comp
  have h := h1.mul (Cpw_hasDerivAt t w ht)
  unfold d2k dd2k
  convert h using 1

/-- ORACLE: spectral-theory/CBaseDeriv.v : Re_d2k_deriv. -/
theorem Re_d2k_deriv (w : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => (d2k w u).re) (dd2k w t).re t := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt t (d2k_hasDerivAt w t ht)
  simpa using this

/-- ORACLE: spectral-theory/CBaseDeriv.v : Im_d2k_deriv. -/
theorem Im_d2k_deriv (w : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => (d2k w u).im) (dd2k w t).im t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t (d2k_hasDerivAt w t ht)
  simpa using this

/-- ORACLE: spectral-theory/CBaseDeriv.v : Cmod_dd2k. -/
theorem Cmod_dd2k (w : ℂ) (t : ℝ) (ht : 1 ≤ t) :
    ‖dd2k w t‖ ≤ (2 * ln t + ln t * ln t * ‖w‖) * Rpower t (w.re - 1) := by
  have htp : 0 < t := by linarith
  have hln : 0 ≤ ln t := by rw [ln_of_pos htp]; exact Real.log_nonneg ht
  have hpred := Rpower_pred t w.re htp
  unfold dd2k
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, Cpw_mod, Cpw_mod, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have : (w - 1).re = w.re - 1 := by simp
  rw [this, ← hpred]
  ring

/-! ## mathlib form -/

/-- For `t > 0`, `d2k` is `(log t)² · t^w` with mathlib's `cpow`. -/
theorem d2k_eq_cpow (w : ℂ) {t : ℝ} (ht : 0 < t) :
    d2k w t = (Real.log t : ℂ) ^ 2 * (t : ℂ) ^ w := by
  rw [d2k, Cpw_eq_cpow ht, ln_of_pos ht]; push_cast; ring

/-- `dd2k` with mathlib's `log`, `cpow` (`t > 0`). -/
theorem dd2k_eq_cpow (w : ℂ) {t : ℝ} (ht : 0 < t) :
    dd2k w t = 2 * (Real.log t : ℂ) / t * (t : ℂ) ^ w
      + (Real.log t : ℂ) ^ 2 * (w * (t : ℂ) ^ (w - 1)) := by
  rw [dd2k, Cpw_eq_cpow ht, Cpw_eq_cpow ht, ln_of_pos ht]; push_cast; ring

/-- The base derivative of `(log u)² u^w`, over mathlib's `cpow`. -/
theorem d2k_cpow_hasDerivAt (w : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => (Real.log u : ℂ) ^ 2 * (u : ℂ) ^ w)
      (2 * (Real.log t : ℂ) / t * (t : ℂ) ^ w
        + (Real.log t : ℂ) ^ 2 * (w * (t : ℂ) ^ (w - 1))) t := by
  rw [← dd2k_eq_cpow w ht]
  exact (d2k_hasDerivAt w t ht).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun u hu => (d2k_eq_cpow w hu).symm)

/-- `Cmod_dd2k` with mathlib's `log`, `rpow`. -/
theorem Cmod_dd2k_rpow (w : ℂ) {t : ℝ} (ht : 1 ≤ t) :
    ‖2 * (Real.log t : ℂ) / t * (t : ℂ) ^ w
        + (Real.log t : ℂ) ^ 2 * (w * (t : ℂ) ^ (w - 1))‖
      ≤ (2 * Real.log t + Real.log t ^ 2 * ‖w‖) * t ^ (w.re - 1) := by
  have htp : 0 < t := by linarith
  have h := Cmod_dd2k w t ht
  rw [dd2k_eq_cpow w htp, ln_of_pos htp, Rpower_eq_rpow htp] at h
  simpa [sq] using h

end TDLean.Spectral.CBaseDeriv
