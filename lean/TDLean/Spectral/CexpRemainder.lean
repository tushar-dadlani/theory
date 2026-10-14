/-
  TDLean.Spectral.CexpRemainder

  ORACLE: spectral-theory/CexpRemainder.v

  What the Rocq file proves. The quadratic remainder bound for the complex exponential,
  `‖exp w − 1 − w‖ ≤ 3‖w‖² exp ‖w‖` (`Cexpf_remainder`), by a second-order mean-value
  bound (`order2_bound`: `|f 1 − f 0 − f'(0)| ≤ M` when `|f''| ≤ M` on `[0,1]`) applied to
  the real and imaginary parts `Rf t = e^{ts} cos(tr)`, `If t = e^{ts} sin(tr)` (`s = Re w`,
  `r = Im w`) of `t ↦ exp(t w)`. Helper lemmas: derivatives of `x·s`, `exp(x s)`, `cos(x r)`,
  `sin(x r)` and of `Rf`, `dRf`, `If`, `dIf`; `√2 ≤ 3/2`; `|s|, |r| ≤ ‖w‖`; `|cos|,|sin| ≤ 1`;
  `e^{ts} ≤ e^{‖w‖}` on `[0,1]`; `‖w‖² = s² + r²`; the second-derivative bound
  `|Rf''|, |If''| ≤ M = 2‖w‖² e^{‖w‖}`; and `Re/Im (exp w − 1 − w) = f 1 − f 0 − f' 0`.

  Transcription. The section variable `w` becomes an explicit argument. `Cexpf` is
  `Complex.exp` (`CexpFull.Cexpf_eq`), `Cmod` is `‖·‖` (`Cmodulus.Cmod_eq_norm`),
  `derivable_pt_lim f t l` is `HasDerivAt f l t` (`CoqReals.derivable_pt_lim_iff`), `MVT_cor2`
  is mathlib's `exists_hasDerivAt_eq_slope`.

  mathlib identification. mathlib has the sharper `Complex.norm_exp_sub_sum_le_norm_mul_exp`
  (at `n = 2`): `‖exp w − 1 − w‖ ≤ ‖w‖² exp ‖w‖` (`Cexpf_remainder_sharp`), i.e. the Coq
  constant `3` can be `1`; and `Complex.norm_exp_sub_one_sub_id_le` gives `‖w‖²` for
  `‖w‖ ≤ 1`.

  Findings. All 23 statements are correct as stated; the constant `3` is an artifact of the
  componentwise route (`√2 · 2 ≤ 3`). No `Admitted`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpFull
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace TDLean.Spectral.CexpRemainder

open Real Set

/-! ## Linear and derivative helpers -/

/-- ORACLE: spectral-theory/CexpRemainder.v : dts. -/
theorem dts (s t : ℝ) : HasDerivAt (fun x => x * s) s t := by
  simpa using (hasDerivAt_id t).mul_const s

/-- ORACLE: spectral-theory/CexpRemainder.v : dexpts. -/
theorem dexpts (s t : ℝ) : HasDerivAt (fun x => exp (x * s)) (exp (t * s) * s) t :=
  (dts s t).exp

/-- ORACLE: spectral-theory/CexpRemainder.v : dcosts. -/
theorem dcosts (r t : ℝ) : HasDerivAt (fun x => cos (x * r)) (-sin (t * r) * r) t :=
  (dts r t).cos

/-- ORACLE: spectral-theory/CexpRemainder.v : dsints. -/
theorem dsints (r t : ℝ) : HasDerivAt (fun x => sin (x * r)) (cos (t * r) * r) t :=
  (dts r t).sin

/-- ORACLE: spectral-theory/CexpRemainder.v : sqrt2_bound. -/
theorem sqrt2_bound : √2 ≤ 3 / 2 := by
  rw [sqrt_le_left (by norm_num)]; norm_num

/-! ## Order-2 bound via a double mean value theorem -/

/-- ORACLE: spectral-theory/CexpRemainder.v : order2_bound.
    If `f' = df`, `df' = ddf` on `[0,1]` and `|ddf| ≤ M` there, then
    `|f 1 − f 0 − df 0| ≤ M`. -/
theorem order2_bound (f df ddf : ℝ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (df t) t)
    (hdf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt df (ddf t) t)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, |ddf t| ≤ M) :
    |f 1 - f 0 - df 0| ≤ M := by
  set g := fun t => f t - df 0 * t
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (df t - df 0) t := fun t ht => by
    simpa using (hf t ht).sub ((hasDerivAt_id t).const_mul (df 0))
  obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope g (fun t => df t - df 0) zero_lt_one
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  have hsub : Icc 0 c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hc.2.le
  obtain ⟨d, hd, hdc⟩ := exists_hasDerivAt_eq_slope df ddf hc.1
    (fun t ht => (hdf t (hsub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hdf t (hsub (Ioo_subset_Icc_self ht)))
  have h1 : f 1 - f 0 - df 0 = ddf d * c := by
    simp only [g] at hgc
    rw [sub_zero] at hdc
    rw [eq_div_iff hc.1.ne'] at hdc
    norm_num at hgc
    linarith
  rw [h1, abs_mul, abs_of_pos hc.1]
  have := hbd d (hsub (Ioo_subset_Icc_self hd))
  nlinarith [abs_nonneg (ddf d), hc.2]

/-! ## The two component functions -/

/-- `Rf t = e^{t s} cos(t r)`, `s = Re w`, `r = Im w`. -/
noncomputable def Rf (w : ℂ) (t : ℝ) : ℝ := exp (t * w.re) * cos (t * w.im)
noncomputable def dRf (w : ℂ) (t : ℝ) : ℝ :=
  exp (t * w.re) * (w.re * cos (t * w.im) - w.im * sin (t * w.im))
noncomputable def ddRf (w : ℂ) (t : ℝ) : ℝ :=
  exp (t * w.re) * ((w.re * w.re - w.im * w.im) * cos (t * w.im)
    - 2 * w.re * w.im * sin (t * w.im))
/-- `If t = e^{t s} sin(t r)`. -/
noncomputable def If (w : ℂ) (t : ℝ) : ℝ := exp (t * w.re) * sin (t * w.im)
noncomputable def dIf (w : ℂ) (t : ℝ) : ℝ :=
  exp (t * w.re) * (w.re * sin (t * w.im) + w.im * cos (t * w.im))
noncomputable def ddIf (w : ℂ) (t : ℝ) : ℝ :=
  exp (t * w.re) * ((w.re * w.re - w.im * w.im) * sin (t * w.im)
    + 2 * w.re * w.im * cos (t * w.im))

/-- ORACLE: spectral-theory/CexpRemainder.v : dRf_ok. -/
theorem dRf_ok (w : ℂ) (t : ℝ) : HasDerivAt (Rf w) (dRf w t) t := by
  convert (dexpts w.re t).mul (dcosts w.im t) using 1; simp only [dRf]; ring

/-- ORACLE: spectral-theory/CexpRemainder.v : ddRf_ok. -/
theorem ddRf_ok (w : ℂ) (t : ℝ) : HasDerivAt (dRf w) (ddRf w t) t := by
  have hin : HasDerivAt (fun x => w.re * cos (x * w.im) - w.im * sin (x * w.im))
      (w.re * (-sin (t * w.im) * w.im) - w.im * (cos (t * w.im) * w.im)) t :=
    ((dcosts w.im t).const_mul w.re).sub ((dsints w.im t).const_mul w.im)
  convert (dexpts w.re t).mul hin using 1; simp only [ddRf]; ring

/-- ORACLE: spectral-theory/CexpRemainder.v : dIf_ok. -/
theorem dIf_ok (w : ℂ) (t : ℝ) : HasDerivAt (If w) (dIf w t) t := by
  convert (dexpts w.re t).mul (dsints w.im t) using 1; simp only [dIf]; ring

/-- ORACLE: spectral-theory/CexpRemainder.v : ddIf_ok. -/
theorem ddIf_ok (w : ℂ) (t : ℝ) : HasDerivAt (dIf w) (ddIf w t) t := by
  have hin : HasDerivAt (fun x => w.re * sin (x * w.im) + w.im * cos (x * w.im))
      (w.re * (cos (t * w.im) * w.im) + w.im * (-sin (t * w.im) * w.im)) t :=
    ((dsints w.im t).const_mul w.re).add ((dcosts w.im t).const_mul w.im)
  convert (dexpts w.re t).mul hin using 1; simp only [ddIf]; ring

/-- The second-derivative bound `M = 2‖w‖² e^{‖w‖}`. -/
noncomputable def M (w : ℂ) : ℝ := 2 * ‖w‖ ^ 2 * exp ‖w‖

/-- ORACLE: spectral-theory/CexpRemainder.v : abs_s_le. -/
theorem abs_s_le (w : ℂ) : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w

/-- ORACLE: spectral-theory/CexpRemainder.v : abs_r_le. -/
theorem abs_r_le (w : ℂ) : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w

/-- ORACLE: spectral-theory/CexpRemainder.v : trig_le1. -/
theorem trig_le1 (x : ℝ) : |cos x| ≤ 1 ∧ |sin x| ≤ 1 := ⟨abs_cos_le_one x, abs_sin_le_one x⟩

/-- ORACLE: spectral-theory/CexpRemainder.v : exp_ts_le. -/
theorem exp_ts_le (w : ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : exp (t * w.re) ≤ exp ‖w‖ := by
  apply exp_le_exp.2
  have h1 := abs_s_le w
  nlinarith [ht.1, ht.2, abs_nonneg w.re, le_abs_self w.re, neg_abs_le w.re]

/-- ORACLE: spectral-theory/CexpRemainder.v : cmod_sq_sr. -/
theorem cmod_sq_sr (w : ℂ) : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

/-- ORACLE: spectral-theory/CexpRemainder.v : E_bound. -/
theorem E_bound (w : ℂ) (c d : ℝ) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |(w.re * w.re - w.im * w.im) * c - 2 * w.re * w.im * d| ≤ 2 * ‖w‖ ^ 2 := by
  rw [cmod_sq_sr]
  set s := w.re; set r := w.im
  have e1 : |s * s - r * r| ≤ s * s + r * r := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have e2 : |2 * s * r| ≤ s * s + r * r :=
    abs_le.2 ⟨by nlinarith [sq_nonneg (s + r)], by nlinarith [sq_nonneg (s - r)]⟩
  have _hsr : 0 ≤ s * s + r * r := by nlinarith [mul_self_nonneg s, mul_self_nonneg r]
  calc |(s * s - r * r) * c - 2 * s * r * d|
      ≤ |(s * s - r * r) * c| + |2 * s * r * d| := abs_sub _ _
    _ = |s * s - r * r| * |c| + |2 * s * r| * |d| := by rw [abs_mul, abs_mul]
    _ ≤ (s * s + r * r) * 1 + (s * s + r * r) * 1 := by
        gcongr
    _ = 2 * (s * s + r * r) := by ring

/-- ORACLE: spectral-theory/CexpRemainder.v : ddRf_bound. -/
theorem ddRf_bound (w : ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |ddRf w t| ≤ M w := by
  rw [ddRf, abs_mul, abs_of_pos (exp_pos _), M]
  have hE := E_bound w _ _ (trig_le1 (t * w.im)).1 (trig_le1 (t * w.im)).2
  have := exp_ts_le w t ht
  calc _ ≤ exp ‖w‖ * (2 * ‖w‖ ^ 2) :=
        mul_le_mul this hE (abs_nonneg _) (exp_pos _).le
    _ = _ := by ring

/-- ORACLE: spectral-theory/CexpRemainder.v : ddIf_bound. -/
theorem ddIf_bound (w : ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |ddIf w t| ≤ M w := by
  rw [ddIf, abs_mul, abs_of_pos (exp_pos _), M]
  have hE := E_bound w _ _ (trig_le1 (t * w.im)).2
    (by rw [abs_neg]; exact (trig_le1 (t * w.im)).1)
  have := exp_ts_le w t ht
  calc _ ≤ exp ‖w‖ * (2 * ‖w‖ ^ 2) := by
        refine mul_le_mul this (le_of_eq_of_le ?_ hE) (abs_nonneg _) (exp_pos _).le
        congr 1; ring
    _ = _ := by ring

/-- ORACLE: spectral-theory/CexpRemainder.v : HM_nonneg. -/
theorem HM_nonneg (w : ℂ) : 0 ≤ M w := by unfold M; positivity

/-- ORACLE: spectral-theory/CexpRemainder.v : Re_diff_eq. -/
theorem Re_diff_eq (w : ℂ) : (Complex.exp w - 1 - w).re = Rf w 1 - Rf w 0 - dRf w 0 := by
  simp [Rf, dRf, Complex.exp_re]

/-- ORACLE: spectral-theory/CexpRemainder.v : Im_diff_eq. -/
theorem Im_diff_eq (w : ℂ) : (Complex.exp w - 1 - w).im = If w 1 - If w 0 - dIf w 0 := by
  simp [If, dIf, Complex.exp_im]

/-- ORACLE: spectral-theory/CexpRemainder.v : Cexpf_remainder_w.
    `‖exp w − 1 − w‖ ≤ 3‖w‖² e^{‖w‖}`, by the Coq route (componentwise order-2 bound). -/
theorem Cexpf_remainder_w (w : ℂ) : ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 * exp ‖w‖ := by
  have hM := HM_nonneg w
  have HR := order2_bound (Rf w) (dRf w) (ddRf w) (M w) hM (fun t _ => dRf_ok w t)
    (fun t _ => ddRf_ok w t) (ddRf_bound w)
  have HI := order2_bound (If w) (dIf w) (ddIf w) (M w) hM (fun t _ => dIf_ok w t)
    (fun t _ => ddIf_ok w t) (ddIf_bound w)
  rw [← Re_diff_eq] at HR; rw [← Im_diff_eq] at HI
  set z := Complex.exp w - 1 - w
  have hsq : ‖z‖ ^ 2 ≤ 2 * M w ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have a := abs_le.1 HR; have b := abs_le.1 HI
    nlinarith
  have h3 : 3 * ‖w‖ ^ 2 * exp ‖w‖ = 3 / 2 * M w := by unfold M; ring
  rw [h3]
  nlinarith [norm_nonneg z]

/-- ORACLE: spectral-theory/CexpRemainder.v : Cexpf_remainder. -/
theorem Cexpf_remainder (w : ℂ) : ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 * exp ‖w‖ :=
  Cexpf_remainder_w w

/-- The Coq statement over `Cexpf` (CexpFull's transcription). -/
theorem Cexpf_remainder_coq (w : ℂ) :
    ‖CexpFull.Cexpf w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 * exp ‖w‖ := by
  rw [CexpFull.Cexpf_eq]; exact Cexpf_remainder w

/-- Sharp form (constant `1` instead of `3`), from mathlib's
    `Complex.norm_exp_sub_sum_le_norm_mul_exp` at `n = 2`. -/
theorem Cexpf_remainder_sharp (w : ℂ) : ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 * exp ‖w‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp w 2
  simpa [Finset.sum_range_succ, sub_sub] using this

end TDLean.Spectral.CexpRemainder
