/-
  TDLean.Spectral.CExpQuot

  ORACLE: spectral-theory/CExpQuot.v

  WHAT IS PROVED. All fifteen Rocq results, which are the SECOND-ORDER REMAINDER of the
  complex exponential and its helpers:
    `‖exp w − 1 − w − w²/2‖ ≤ 6 ‖w‖³ e^{‖w‖}`   (`Cexpf_remainder2`),
  by one mean-value step per component: with `Rf t = e^{t Re w} cos (t Im w)`,
  `If t = e^{t Re w} sin (t Im w)` (the parts of `e^{tw}`, `Cexpf_tw`) and
  `Gr`, `Gi` = these minus their degree-2 Taylor polynomials, the `t`-derivatives
  `dGr`, `dGi` are the parts of `w · (e^{tw} − 1 − tw)` (`dG_eq`), bounded through the
  first-order remainder `CexpRemainder.Cexpf_remainder_w` (`dG_bound`), and `mvt_bound`
  gives `|Gr 1|, |Gi 1| ≤ 3‖w‖³e^{‖w‖}`. Helpers: `exp_mono_le`, `mvt_bound`,
  `Cmod_split` (`‖z‖ ≤ |Re z| + |Im z|`), `Re_le_Cmod'`, `Im_le_Cmod'`, `dRf_ok'`, `dIf_ok'`,
  `dRf_eq`, `dIf_eq`, `Gr_deriv`, `Gi_deriv`.

  WHAT IS NOT IN THE ROCQ FILE. The header announces `E(u) = (e^u − 1)/u` "as an ENTIRE
  function", the factorisation `[b^w − a^w]/w = a^w · L · E(wL)`, and its use for the zeta
  term at `s = 1`. None of this is defined or proved in the file: it stops at the remainder
  bound (the stated prerequisite for holomorphy of `E` at `0`). Over mathlib, `E` is
  `dslope Complex.exp 0`, and its entireness is one line from the removable-singularity
  theorem (`expQuot_differentiable`, with `expQuot_of_ne`, `expQuot_zero`); these are extras,
  not Rocq results.

  MATHLIB IDENTIFICATIONS. `Cexpf = Complex.exp`, `Cmod = ‖·‖`, `RtoC = ofReal`,
  `derivable_pt_lim ↔ HasDerivAt`, `MVT_cor2` ↦ `exists_hasDerivAt_eq_slope`; `Rf`, `If`,
  `dRf`, `dIf` are `CexpRemainder`'s (same definitions as the Rocq `Let`s), `Cmod_split` is
  `Complex.norm_le_abs_re_add_abs_im`, `Re_le_Cmod'`/`Im_le_Cmod'` are
  `Complex.abs_re_le_norm`/`abs_im_le_norm`.

  FINDINGS. All true as stated. The constant `6` is an artifact (componentwise route on top
  of the first-order constant `3`): mathlib's `Complex.norm_exp_sub_sum_le_norm_mul_exp` at
  `n = 3` gives `‖exp w − 1 − w − w²/2‖ ≤ ‖w‖³ e^{‖w‖}` (`Cexpf_remainder2_sharp`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CexpRemainder
import TDLean.Spectral.CexpfDeriv
import Mathlib.Analysis.Complex.RemovableSingularity

namespace TDLean.Spectral.CExpQuot

open Real Set TDLean.Spectral.CexpRemainder

/-! ## A. A one-MVT bound and modulus helpers -/

/-- ORACLE: spectral-theory/CExpQuot.v : exp_mono_le. -/
theorem exp_mono_le (a b : ℝ) (h : a ≤ b) : exp a ≤ exp b := exp_le_exp.2 h

/-- ORACLE: spectral-theory/CExpQuot.v : mvt_bound. -/
theorem mvt_bound (f df : ℝ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (df t) t)
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, |df t| ≤ M) : |f 1 - f 0| ≤ M := by
  obtain ⟨c, hc, hfc⟩ := exists_hasDerivAt_eq_slope f df zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  rw [sub_zero, div_one] at hfc
  rw [← hfc]; exact hbd c (Ioo_subset_Icc_self hc)

/-- ORACLE: spectral-theory/CExpQuot.v : Cmod_split. -/
theorem Cmod_split (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z

/-- ORACLE: spectral-theory/CExpQuot.v : Re_le_Cmod'. -/
theorem Re_le_Cmod' (z : ℂ) : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z

/-- ORACLE: spectral-theory/CExpQuot.v : Im_le_Cmod'. -/
theorem Im_le_Cmod' (z : ℂ) : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z

/-! ## B. The second-order remainder -/

/-- ORACLE: spectral-theory/CExpQuot.v : dRf_ok'. -/
theorem dRf_ok' (w : ℂ) (t : ℝ) : HasDerivAt (Rf w) (dRf w t) t := dRf_ok w t

/-- ORACLE: spectral-theory/CExpQuot.v : dIf_ok'. -/
theorem dIf_ok' (w : ℂ) (t : ℝ) : HasDerivAt (If w) (dIf w t) t := dIf_ok w t

/-- ORACLE: spectral-theory/CExpQuot.v : Cexpf_tw. `e^{tw} = Rf t + i If t`. -/
theorem Cexpf_tw (w : ℂ) (t : ℝ) : Complex.exp ((t : ℂ) * w) = ⟨Rf w t, If w t⟩ := by
  apply Complex.ext <;> simp [Rf, If, Complex.exp_re, Complex.exp_im]

/-- ORACLE: spectral-theory/CExpQuot.v : dRf_eq. -/
theorem dRf_eq (w : ℂ) (t : ℝ) : dRf w t = (w * Complex.exp ((t : ℂ) * w)).re := by
  rw [Cexpf_tw]; simp only [dRf, Rf, If, Complex.mul_re]; ring

/-- ORACLE: spectral-theory/CExpQuot.v : dIf_eq. -/
theorem dIf_eq (w : ℂ) (t : ℝ) : dIf w t = (w * Complex.exp ((t : ℂ) * w)).im := by
  rw [Cexpf_tw]; simp only [dIf, Rf, If, Complex.mul_im]; ring

/-- `Re e^{tw}` minus its degree-2 Taylor polynomial. -/
noncomputable def Gr (w : ℂ) (t : ℝ) : ℝ :=
  Rf w t - (1 + w.re * t + (w.re * w.re - w.im * w.im) / 2 * t ^ 2)
noncomputable def dGr (w : ℂ) (t : ℝ) : ℝ := dRf w t - (w.re + (w.re * w.re - w.im * w.im) * t)
/-- `Im e^{tw}` minus its degree-2 Taylor polynomial. -/
noncomputable def Gi (w : ℂ) (t : ℝ) : ℝ := If w t - (w.im * t + w.re * w.im * t ^ 2)
noncomputable def dGi (w : ℂ) (t : ℝ) : ℝ := dIf w t - (w.im + 2 * (w.re * w.im) * t)

/-- ORACLE: spectral-theory/CExpQuot.v : Gr_deriv. -/
theorem Gr_deriv (w : ℂ) (t : ℝ) : HasDerivAt (Gr w) (dGr w t) t := by
  have hp : HasDerivAt (fun x : ℝ => 1 + w.re * x + (w.re * w.re - w.im * w.im) / 2 * x ^ 2)
      (w.re + (w.re * w.re - w.im * w.im) * t) t := by
    have := (((hasDerivAt_id t).const_mul w.re).const_add 1).add
      ((hasDerivAt_pow 2 t).const_mul ((w.re * w.re - w.im * w.im) / 2))
    convert this using 1; simp; ring
  exact (dRf_ok w t).sub hp

/-- ORACLE: spectral-theory/CExpQuot.v : Gi_deriv. -/
theorem Gi_deriv (w : ℂ) (t : ℝ) : HasDerivAt (Gi w) (dGi w t) t := by
  have hp : HasDerivAt (fun x : ℝ => w.im * x + w.re * w.im * x ^ 2)
      (w.im + 2 * (w.re * w.im) * t) t := by
    have := ((hasDerivAt_id t).const_mul w.im).add
      ((hasDerivAt_pow 2 t).const_mul (w.re * w.im))
    convert this using 1; simp; ring
  exact (dIf_ok w t).sub hp

/-- ORACLE: spectral-theory/CExpQuot.v : dG_eq.
    `dGr`, `dGi` are the parts of `w · (e^{tw} − 1 − tw)`. -/
theorem dG_eq (w : ℂ) (t : ℝ) :
    dGr w t = (w * (Complex.exp ((t : ℂ) * w) - 1 - (t : ℂ) * w)).re ∧
      dGi w t = (w * (Complex.exp ((t : ℂ) * w) - 1 - (t : ℂ) * w)).im := by
  rw [Cexpf_tw]
  constructor
  · simp only [dGr, dRf, Rf, If, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [dGi, dIf, Rf, If, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- ORACLE: spectral-theory/CExpQuot.v : dG_bound. -/
theorem dG_bound (w : ℂ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |dGr w t| ≤ 3 * ‖w‖ ^ 3 * exp ‖w‖ ∧ |dGi w t| ≤ 3 * ‖w‖ ^ 3 * exp ‖w‖ := by
  set u : ℂ := (t : ℂ) * w
  have hmu : ‖u‖ = t * ‖w‖ := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
  have hw := norm_nonneg w
  have hle : ‖u‖ ≤ ‖w‖ := by rw [hmu]; nlinarith [ht.2]
  have hD : ‖Complex.exp u - 1 - u‖ ≤ 3 * ‖w‖ ^ 2 * exp ‖w‖ := by
    refine (Cexpf_remainder_w u).trans ?_
    have h1 : ‖u‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hle 2
    have h2 : exp ‖u‖ ≤ exp ‖w‖ := exp_mono_le _ _ hle
    have := exp_pos ‖u‖
    have := sq_nonneg ‖u‖
    nlinarith
  have hprod : ‖w * (Complex.exp u - 1 - u)‖ ≤ 3 * ‖w‖ ^ 3 * exp ‖w‖ := by
    rw [norm_mul]
    calc ‖w‖ * ‖Complex.exp u - 1 - u‖ ≤ ‖w‖ * (3 * ‖w‖ ^ 2 * exp ‖w‖) :=
          mul_le_mul_of_nonneg_left hD hw
      _ = _ := by ring
  obtain ⟨Er, Ei⟩ := dG_eq w t
  exact ⟨Er ▸ (Re_le_Cmod' _).trans hprod, Ei ▸ (Im_le_Cmod' _).trans hprod⟩

/-- ORACLE: spectral-theory/CExpQuot.v : Cexpf_remainder2.
    `‖e^w − 1 − w − w²/2‖ ≤ 6 ‖w‖³ e^{‖w‖}`. -/
theorem Cexpf_remainder2 (w : ℂ) :
    ‖Complex.exp w - 1 - w - ((2⁻¹ : ℝ) : ℂ) * (w * w)‖ ≤ 6 * ‖w‖ ^ 3 * exp ‖w‖ := by
  have hM : 0 ≤ 3 * ‖w‖ ^ 3 * exp ‖w‖ := by positivity
  have hr := mvt_bound (Gr w) (dGr w) _ hM (fun t _ => Gr_deriv w t)
    (fun t ht => (dG_bound w t ht).1)
  have hi := mvt_bound (Gi w) (dGi w) _ hM (fun t _ => Gi_deriv w t)
    (fun t ht => (dG_bound w t ht).2)
  have hc : Complex.exp w = ⟨Rf w 1, If w 1⟩ := by
    rw [← Cexpf_tw]; simp
  have Er0 : Gr w 0 = 0 := by simp [Gr, Rf]
  have Ei0 : Gi w 0 = 0 := by simp [Gi, If]
  set T := Complex.exp w - 1 - w - ((2⁻¹ : ℝ) : ℂ) * (w * w)
  have ETr : T.re = Gr w 1 := by
    simp only [T, hc, Gr, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have ETi : T.im = Gi w 1 := by
    simp only [T, hc, Gi, Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Er0, sub_zero] at hr
  rw [Ei0, sub_zero] at hi
  refine (Cmod_split T).trans ?_
  rw [ETr, ETi]
  linarith

/-- Sharp form (constant `1` instead of `6`), from mathlib's
    `Complex.norm_exp_sub_sum_le_norm_mul_exp` at `n = 3`. -/
theorem Cexpf_remainder2_sharp (w : ℂ) :
    ‖Complex.exp w - 1 - w - ((2⁻¹ : ℝ) : ℂ) * (w * w)‖ ≤ ‖w‖ ^ 3 * exp ‖w‖ := by
  have := Complex.norm_exp_sub_sum_le_norm_mul_exp w 3
  have e : Complex.exp w - 1 - w - ((2⁻¹ : ℝ) : ℂ) * (w * w)
      = Complex.exp w - ∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast
    ring
  rw [e]; exact this

/-! ## The function the header announces: `E(u) = (e^u − 1)/u`, entire (extras) -/

/-- `E = dslope exp 0`: `(e^u − 1)/u` off `0`, `1` at `0`. -/
noncomputable def expQuot : ℂ → ℂ := dslope Complex.exp 0

theorem expQuot_of_ne {u : ℂ} (hu : u ≠ 0) : expQuot u = (Complex.exp u - 1) / u := by
  rw [expQuot, dslope_of_ne _ hu, slope_def_field, Complex.exp_zero, sub_zero]

theorem expQuot_zero : expQuot 0 = 1 := by
  rw [expQuot, dslope_same, Complex.deriv_exp, Complex.exp_zero]

/-- `E(u) = (e^u − 1)/u` is entire (removable singularity at `0`). -/
theorem expQuot_differentiable : Differentiable ℂ expQuot := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2
    Complex.differentiable_exp.differentiableOn

end TDLean.Spectral.CExpQuot
