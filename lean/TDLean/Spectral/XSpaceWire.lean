/-
  TDLean.Spectral.XSpaceWire

  ORACLE: spectral-theory/XSpaceWire.v

  WHAT THE ROCQ FILE PROVES. On the critical line `crit t = ½ + it` the Mellin exponent
  `crit t · ½ − 1` has real part `−3/4` and imaginary part `t/2` (`crit_w_re`, `crit_w_im`), so
  for `u ≥ 1`: `Re wkerC(crit t) u = ψ(u) · u^{−3/4} cos((t/2) log u)` (`Re_wkerC_crit`);
  substituting `u = eˣ`: `Re wkerC(crit t)(eˣ) · eˣ = gint t x` for `x ≥ 0` (`gint_from_wker`,
  `gint = IntegrandLip.gint`); hence for `L ≥ 0`
    `∫₁^{e^L} Re wkerC(crit t) u du = ∫₀^L gint t x dx`                (`ReTC_xspace`).
  The rest is transport plumbing (`RI_ends`, `subst_fun_eq`, `subst_RI`, `outer_RI`).
  All 8 Rocq results are ported with their names.

  TRANSCRIPTION. `Riemann_integrable`/`RiemannInt` are `RiemannInt.Riemann_integrable`/
  `RiemannInt.RiemannInt` (`RiemannInt_eq`: `= ∫ x in a..b`, every witness); `subst_RI`,
  `outer_RI` are `def`s (Rocq's `Riemann_integrable` is a `Type`), built with
  `RiemannSumGeneral.riemann_integrable_of_continuousOn`; `derive exp_C1 (diff0 exp_C1)` is
  `deriv exp_C1`; `Cmul (crit t) (RtoC (/2))` is `crit t * 2⁻¹`.

  BEYOND ROCQ.
  * `ReTC_xspace_integral`: the same identity for mathlib's interval integrals (no witnesses).
  * `ReTC_xspace_tail_bound`: with `ReTCTailBound.ReTC_tail_bound` at `X = e^L`:
    `|Re TC(crit t) − ∫₀^L gint t| ≤ Cc e^{−π e^L}/π` for `L ≥ 0`, so Re TC on the critical
    line (and hence `Ξ(t)`, `xir_approx_xspace`) is the x-space quadrature target up to a
    doubly-exponentially small error.

  FINDINGS. All true as stated, nothing vacuous. `RI_ends` and `subst_fun_eq` are pure
  transport (in Lean `exp_C1` is `exp` and `RiemannInt` does not depend on its witness).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ReTCTailBound
import TDLean.Spectral.XSpaceIntegral
import TDLean.Spectral.IntegrandLip
import TDLean.Spectral.RiemannSumGeneral

namespace TDLean.Spectral.XSpaceWire

open Real Set MeasureTheory
open TDLean.Spectral.ThetaTailEntire (TC wkerC cont_wkerC_re)
open TDLean.Spectral.CoherenceSingularity (crit xir)
open TDLean.Spectral.MellinElem (clamp_id)
open TDLean.Spectral.RiemannPsi (Psi)
open TDLean.Spectral.IntegrandLip (gint)
open TDLean.Spectral.XSpaceIntegral (exp_C1 exp_C1_val)
open TDLean.Spectral.RiemannInt (Riemann_integrable RiemannInt RiemannInt_eq)

/-! ## A. The exponent of the Mellin kernel on the critical line -/

/-- ORACLE: spectral-theory/XSpaceWire.v : crit_w_re. `Re (crit t · ½ − 1) = −3/4`. -/
theorem crit_w_re (t : ℝ) : (crit t * ((2⁻¹ : ℝ) : ℂ) - 1).re = -(3 / 4) := by
  simp [crit]; norm_num

/-- ORACLE: spectral-theory/XSpaceWire.v : crit_w_im. `Im (crit t · ½ − 1) = t/2`. -/
theorem crit_w_im (t : ℝ) : (crit t * ((2⁻¹ : ℝ) : ℂ) - 1).im = t / 2 := by
  simp [crit]; ring

/-- ORACLE: spectral-theory/XSpaceWire.v : Re_wkerC_crit.
For `u ≥ 1`, `Re wkerC(½ + it) u = ψ(u) · (u^{−3/4} cos((t/2) log u))`. -/
theorem Re_wkerC_crit (t u : ℝ) (hu : 1 ≤ u) :
    (wkerC (crit t) u).re = Psi u * (u ^ (-(3 / 4) : ℝ) * Real.cos (t / 2 * Real.log u)) := by
  have hu0 : 0 < u := by linarith
  rw [ThetaTailEntire.wkerC, clamp_id u hu, Complex.re_ofReal_mul,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hu0.ne'), ← Complex.ofReal_log hu0.le,
    Complex.exp_re, Real.rpow_def_of_pos hu0]
  have hw : crit t / 2 - 1 = ((-(3 / 4) : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [crit]; norm_num
  rw [hw]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  ring_nf

/-! ## B. The substituted integrand is `gint` -/

/-- ORACLE: spectral-theory/XSpaceWire.v : gint_from_wker.
`Re wkerC(½ + it)(eˣ) · eˣ = gint t x` for `x ≥ 0`. -/
theorem gint_from_wker (t x : ℝ) (hx : 0 ≤ x) :
    (wkerC (crit t) (Real.exp x)).re * Real.exp x = gint t x := by
  rw [Re_wkerC_crit t _ (Real.one_le_exp hx), Real.log_exp, ← Real.exp_mul,
    IntegrandLip.gint, PsiXDeriv.GPsi, IntegrandLip.Qe, IntegrandLip.Ct]
  have : Real.exp (x * -(3 / 4)) * Real.exp x = Real.exp (4⁻¹ * x) := by
    rw [← Real.exp_add]; ring_nf
  rw [← this]; ring

/-! ## C. Transports -/

/-- ORACLE: spectral-theory/XSpaceWire.v : RI_ends.
Equal endpoints give equal Riemann integrals (any witnesses). -/
theorem RI_ends (f : ℝ → ℝ) (a b a' b' : ℝ) (pr : Riemann_integrable f a b)
    (pr' : Riemann_integrable f a' b') (E1 : a = a') (E2 : b = b') :
    RiemannInt pr = RiemannInt pr' := by
  subst E1 E2; rw [RiemannInt_eq, RiemannInt_eq]

/-- ORACLE: spectral-theory/XSpaceWire.v : subst_fun_eq.
`Re wkerC(crit t)(exp_C1 x) · exp_C1'(x) = Re wkerC(crit t)(eˣ) · eˣ` as functions. -/
theorem subst_fun_eq (t : ℝ) :
    (fun x => (wkerC (crit t) (exp_C1 x)).re * deriv exp_C1 x) =
      fun x => (wkerC (crit t) (Real.exp x)).re * Real.exp x := by
  funext x
  rw [exp_C1_val, (XSpaceIntegral.exp_C1_deriv x).deriv]

theorem continuous_subst (t : ℝ) :
    Continuous fun x => (wkerC (crit t) (Real.exp x)).re * Real.exp x :=
  ((cont_wkerC_re (crit t)).comp Real.continuous_exp).mul Real.continuous_exp

/-- ORACLE: spectral-theory/XSpaceWire.v : subst_RI. A Riemann-integrability witness for the
substituted integrand on `[0, L]` (a `def`: Rocq's `Riemann_integrable` is a `Type`). -/
noncomputable def subst_RI (t L : ℝ) (hL : 0 ≤ L) :
    Riemann_integrable (fun x => (wkerC (crit t) (exp_C1 x)).re * deriv exp_C1 x) 0 L := by
  rw [subst_fun_eq]
  exact RiemannSumGeneral.riemann_integrable_of_continuousOn hL
    (continuous_subst t).continuousOn

/-- ORACLE: spectral-theory/XSpaceWire.v : outer_RI. A Riemann-integrability witness for
`Re wkerC(crit t)` on `[exp_C1 0, exp_C1 L]`. -/
noncomputable def outer_RI (t L : ℝ) (hL : 0 ≤ L) :
    Riemann_integrable (fun u => (wkerC (crit t) u).re) (exp_C1 0) (exp_C1 L) :=
  RiemannSumGeneral.riemann_integrable_of_continuousOn
    (by rw [exp_C1_val, exp_C1_val]; exact Real.exp_le_exp.2 hL)
    (cont_wkerC_re (crit t)).continuousOn

/-! ## D. The wiring -/

/-- **Beyond Rocq** (mathlib form). `∫₁^{e^L} Re wkerC(½ + it) = ∫₀^L gint t` for `L ≥ 0`. -/
theorem ReTC_xspace_integral (t L : ℝ) (hL : 0 ≤ L) :
    ∫ u in (1 : ℝ)..Real.exp L, (wkerC (crit t) u).re = ∫ x in (0 : ℝ)..L, gint t x := by
  rw [← XSpaceIntegral.xspace_substitution_uIcc _ L (cont_wkerC_re (crit t)).continuousOn]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hL] at hx
  exact gint_from_wker t x hx.1

/-- ORACLE: spectral-theory/XSpaceWire.v : ReTC_xspace.
`∫₁^{e^L} Re wkerC(½ + it) u du = ∫₀^L gint t x dx` for `L ≥ 0` (any witnesses). -/
theorem ReTC_xspace (t L : ℝ)
    (prX : Riemann_integrable (fun u => (wkerC (crit t) u).re) 1 (Real.exp L))
    (prx : Riemann_integrable (gint t) 0 L) (hL : 0 ≤ L) :
    RiemannInt prX = RiemannInt prx := by
  rw [RiemannInt_eq, RiemannInt_eq]; exact ReTC_xspace_integral t L hL

/-- **Beyond Rocq.** `|Re TC(½ + it) − ∫₀^L gint t| ≤ Cc e^{−π e^L}/π` for `L ≥ 0`. -/
theorem ReTC_xspace_tail_bound (t L : ℝ) (hL : 0 ≤ L) :
    |(TC (crit t)).re - ∫ x in (0 : ℝ)..L, gint t x| ≤
      ReTCTailBound.Cc * Real.exp (-(π * Real.exp L)) / π := by
  rw [← ReTC_xspace_integral t L hL]
  exact ReTCTailBound.ReTC_tail_bound t _ (Real.one_le_exp hL)

/-- **Beyond Rocq.** Riemann's `Ξ(t)` from the x-space integral:
`|Ξ(t) − (½ − (t² + ¼) ∫₀^L gint t)| ≤ (t² + ¼) Cc e^{−π e^L}/π` for `L ≥ 0`. -/
theorem xir_approx_xspace (t L : ℝ) (hL : 0 ≤ L) :
    |xir t - (1 / 2 - (t ^ 2 + 1 / 4) * ∫ x in (0 : ℝ)..L, gint t x)| ≤
      (t ^ 2 + 1 / 4) * (ReTCTailBound.Cc * Real.exp (-(π * Real.exp L)) / π) := by
  rw [← ReTC_xspace_integral t L hL]
  exact ReTCTailBound.xir_approx t _ (Real.one_le_exp hL)

end TDLean.Spectral.XSpaceWire
