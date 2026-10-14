/-
  TDLean.Spectral.CBaseDeriv3

  ORACLE: spectral-theory/CBaseDeriv3.v

  WHAT IS PROVED. All four Rocq results, one order up from `CBaseDeriv`. For the kernel
  `d3kb w t = -(ln t)³ · Cpw t w` and its claimed base derivative
  `dd3kb w t = -(3 (ln t)² / t) · Cpw t w - (ln t)³ · w · Cpw t (w - 1)`:
  `d/du (ln u)³ = 3 (ln t)² / t` at `t > 0` (`dln_cube`); the real and imaginary parts of
  `d3kb w` have derivatives `Re (dd3kb w t)`, `Im (dd3kb w t)` at `t > 0`
  (`Re_d3kb_deriv`, `Im_d3kb_deriv`); and for `t ≥ 1`,
  `‖dd3kb w t‖ ≤ (3 (ln t)² + (ln t)³ ‖w‖) · Rpower t (Re w - 1)` (`Cmod_dd3kb`).

  MATHLIB IDENTIFICATIONS. The two componentwise derivatives are the parts of one complex
  derivative `HasDerivAt (d3kb w) (dd3kb w t) t` (`d3kb_hasDerivAt`). For `t > 0`,
  `d3kb w t = -(Real.log t)³ · (t : ℂ)^w` (`d3kb_eq_cpow`), with the derivative over
  mathlib's `cpow` (`d3kb_cpow_hasDerivAt`) and the bound with `Real.log`, `rpow`
  (`Cmod_dd3kb_rpow`). Rocq's `ln`, `Rpower`, `Cpw` are `CoqReals.ln`, `CoqReals.Rpower`,
  `CexpFull.Cpw`; `derivable_pt_lim f t l` is `HasDerivAt f l t`.

  FINDINGS. All true as stated. As in `CBaseDeriv`, the bound is the triangle inequality
  applied to an exact computation of the two moduli. No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CBaseDeriv

namespace TDLean.Spectral.CBaseDeriv3

open Complex Filter Topology TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals
  TDLean.Spectral.CPowBase TDLean.Spectral.CBaseDeriv

/-- ORACLE: spectral-theory/CBaseDeriv3.v : dln_cube. -/
theorem dln_cube (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => ln u * ln u * ln u) (3 * (ln t * ln t) * t⁻¹) t := by
  have hl : HasDerivAt (fun u => ln u) t⁻¹ t :=
    (Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq (ln_eventually ht)
  convert (dln_sq t ht).mul hl using 1
  ring

/-- Transcription of `d3kb`: `-(ln t)³ · t^w`. -/
noncomputable def d3kb (w : ℂ) (t : ℝ) : ℂ := ((-(ln t * ln t * ln t) : ℝ) : ℂ) * Cpw t w

/-- Transcription of `dd3kb`. -/
noncomputable def dd3kb (w : ℂ) (t : ℝ) : ℂ :=
  ((-(3 * (ln t * ln t) * t⁻¹) : ℝ) : ℂ) * Cpw t w
    + ((-(ln t * ln t * ln t) : ℝ) : ℂ) * (w * Cpw t (w - 1))

/-- The complex derivative behind `Re_d3kb_deriv`, `Im_d3kb_deriv`. -/
theorem d3kb_hasDerivAt (w : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (d3kb w) (dd3kb w t) t := by
  have h1 := (dln_cube t ht).neg.ofReal_comp
  have h := h1.mul (Cpw_hasDerivAt t w ht)
  unfold d3kb dd3kb
  convert h using 1

/-- ORACLE: spectral-theory/CBaseDeriv3.v : Re_d3kb_deriv. -/
theorem Re_d3kb_deriv (w : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => (d3kb w u).re) (dd3kb w t).re t := by
  have := reCLM.hasFDerivAt.comp_hasDerivAt t (d3kb_hasDerivAt w t ht)
  simpa using this

/-- ORACLE: spectral-theory/CBaseDeriv3.v : Im_d3kb_deriv. -/
theorem Im_d3kb_deriv (w : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => (d3kb w u).im) (dd3kb w t).im t := by
  have := imCLM.hasFDerivAt.comp_hasDerivAt t (d3kb_hasDerivAt w t ht)
  simpa using this

/-- ORACLE: spectral-theory/CBaseDeriv3.v : Cmod_dd3kb. -/
theorem Cmod_dd3kb (w : ℂ) (t : ℝ) (ht : 1 ≤ t) :
    ‖dd3kb w t‖ ≤ (3 * (ln t * ln t) + ln t * ln t * ln t * ‖w‖) * Rpower t (w.re - 1) := by
  have htp : 0 < t := by linarith
  have hln : 0 ≤ ln t := by rw [ln_of_pos htp]; exact Real.log_nonneg ht
  have hpred := Rpower_pred t w.re htp
  unfold dd3kb
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, Cpw_mod, Cpw_mod, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonpos (by simp only [neg_nonpos]; positivity),
    Real.norm_of_nonpos (by simp only [neg_nonpos]; positivity)]
  have : (w - 1).re = w.re - 1 := by simp
  rw [this, ← hpred]
  ring

/-! ## mathlib form -/

/-- For `t > 0`, `d3kb w t = -(log t)³ · t^w` with mathlib's `cpow`. -/
theorem d3kb_eq_cpow (w : ℂ) {t : ℝ} (ht : 0 < t) :
    d3kb w t = -(Real.log t : ℂ) ^ 3 * (t : ℂ) ^ w := by
  rw [d3kb, Cpw_eq_cpow ht, ln_of_pos ht]; push_cast; ring

/-- `dd3kb` with mathlib's `log`, `cpow` (`t > 0`). -/
theorem dd3kb_eq_cpow (w : ℂ) {t : ℝ} (ht : 0 < t) :
    dd3kb w t = -(3 * (Real.log t : ℂ) ^ 2 / t) * (t : ℂ) ^ w
      - (Real.log t : ℂ) ^ 3 * (w * (t : ℂ) ^ (w - 1)) := by
  rw [dd3kb, Cpw_eq_cpow ht, Cpw_eq_cpow ht, ln_of_pos ht]; push_cast; ring

/-- The base derivative of `-(log u)³ u^w`, over mathlib's `cpow`. -/
theorem d3kb_cpow_hasDerivAt (w : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => -(Real.log u : ℂ) ^ 3 * (u : ℂ) ^ w)
      (-(3 * (Real.log t : ℂ) ^ 2 / t) * (t : ℂ) ^ w
        - (Real.log t : ℂ) ^ 3 * (w * (t : ℂ) ^ (w - 1))) t := by
  rw [← dd3kb_eq_cpow w ht]
  exact (d3kb_hasDerivAt w t ht).congr_of_eventuallyEq
    ((lt_mem_nhds ht).mono fun u hu => (d3kb_eq_cpow w hu).symm)

/-- `Cmod_dd3kb` with mathlib's `log`, `rpow`. -/
theorem Cmod_dd3kb_rpow (w : ℂ) {t : ℝ} (ht : 1 ≤ t) :
    ‖-(3 * (Real.log t : ℂ) ^ 2 / t) * (t : ℂ) ^ w
        - (Real.log t : ℂ) ^ 3 * (w * (t : ℂ) ^ (w - 1))‖
      ≤ (3 * Real.log t ^ 2 + Real.log t ^ 3 * ‖w‖) * t ^ (w.re - 1) := by
  have htp : 0 < t := by linarith
  have h := Cmod_dd3kb w t ht
  rw [dd3kb_eq_cpow w htp, ln_of_pos htp, Rpower_eq_rpow htp] at h
  convert h using 2; ring

end TDLean.Spectral.CBaseDeriv3
