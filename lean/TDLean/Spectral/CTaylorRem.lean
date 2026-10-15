/-
  TDLean.Spectral.CTaylorRem

  ORACLE: spectral-theory/CTaylorRem.v

  WHAT THE ROCQ FILE PROVES. Taylor's formula with remainder at the centre `0`, and its
  vanishing corollary. For `f` with a complex derivative everywhere, `0 < R`, `|w| < R`, and
  the integrands over `u ∈ [0, 2π]` (with `z = arc R u`, `z' = arc' R u`)
    `pki k = f z / z^{k+1} · z'`, `cci k = w^k f z / z^{k+1} · z'`,
    `rri n = f z · w^n/(z^n (z − w)) · z'`, `kki = f z /(z − w) · z'`:
  * `kki_split` (pointwise geometric split, from `CTaylor.kernel_geom`), `kki_cauchy`
    (`∫ kki = 2πi f(w)`, from `CCauchyFull.cauchy_interior`), `taylor_remainder`
    (`2πi f(w) = Σ_{k<n} ∫ cci k + ∫ rri n`);
  * `rem_ML`: `|∫ rri n| ≤ 2 · (M R/(R − |w|) · (|w|/R)ⁿ) · 2π` when `|f| ≤ M` on the circle;
  * `taylor_center_zero`: if every `a_k = ∫ pki k` vanishes then `f(w) = 0`;
  * helpers `Cmod_Cpow`, `pow_div`, `le_all_pow_zero`, `Csum_zero`, `distrib`, `arc_ne0`,
    `arcw_ne`, `arcpow_ne0`, `Cpow_arc_cont`, `Hpki`, `Hcci`, `Hrri`, `Hkki` (continuity),
    `cci_pki`.
  All 19 Rocq results and the 4 definitions are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Cpow a k` is `a ^ k`, `Csum g n` is `∑ k ∈ range n, g k`,
  `Cmod` is `‖·‖`, `Cinv` is `⁻¹`, `mkC 0 (2π)` is `⟨0, 2π⟩`; `arc`, `arc'` are
  `CPathIntegral`'s (`= circleMap 0 R`, its derivative); `is_Cderiv` is `HasDerivAt`;
  `Ccont` is `Continuous`; `Cintf h Hh 0 (2π)` is `∫ u in 0..2π, h u` (`CIntegral2.Cintf_eq`,
  exact for the continuous integrands here); `tterm`, `trem` are `CTaylor`'s.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `pki_integral_eq_iteratedDeriv`: `a_k = ∫ pki k = 2πi/k! · f^{(k)}(0)` for entire `f`
    (`DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul`), via
    `pki_integral_eq_circleIntegral`: `a_k = ∮_{|z|=R} f(z)/z^{k+1} dz`.
  * `eq_zero_of_taylor_coeffs_zero`: the honest B4 for entire `f`: all `a_k = 0` gives
    `f = 0` everywhere (`taylor_center_zero` on the disc, then the identity theorem
    `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).

  FINDINGS. All true as stated, nothing vacuous. The section hypotheses `Hfcc : CcontC f` and
  `Hfbd` (a bound for `f` on the circle) are implied by `Hfhol` (`f` is continuous, the circle
  compact), and `HR : 0 < R` by `|w| < R`; the factor `2` of `rem_ML` is the `Cintf_ML`
  artifact (`rem_ML_sharp` has `1`). `taylor_center_zero_honest` assumes only
  `Differentiable ℂ f` and `|w| < R`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.CSegInt
import TDLean.Spectral.CPathIntegral
import TDLean.Spectral.CGoursatLin
import TDLean.Spectral.CLeibniz
import TDLean.Spectral.CWinding
import TDLean.Spectral.CDeriv
import TDLean.Spectral.Holomorphic
import TDLean.Spectral.RootsOfUnity
import TDLean.Spectral.CTaylor
import TDLean.Spectral.CWindingOffCenter
import TDLean.Spectral.CCauchyFull
import TDLean.Spectral.CHoloCcontC
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness

namespace TDLean.Spectral.CTaylorRem

open Complex Finset Filter Topology MeasureTheory TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt
open TDLean.Spectral.CTaylor (tterm trem kernel_geom)

/-- ORACLE: spectral-theory/CTaylorRem.v : Cmod_Cpow. -/
theorem Cmod_Cpow (a : ℂ) (k : ℕ) : ‖a ^ k‖ = ‖a‖ ^ k := norm_pow a k

/-- ORACLE: spectral-theory/CTaylorRem.v : pow_div. -/
theorem pow_div (a b : ℝ) (n : ℕ) (_hb : b ≠ 0) : (a / b) ^ n = a ^ n / b ^ n := div_pow a b n

/-- ORACLE: spectral-theory/CTaylorRem.v : le_all_pow_zero. -/
theorem le_all_pow_zero (X K r : ℝ) (HX : 0 ≤ X) (_Hr0 : 0 ≤ r) (Hr1 : r < 1) (HK : 0 ≤ K)
    (Hle : ∀ n : ℕ, X ≤ K * r ^ n) : X = 0 := by
  by_contra hne
  have hX : 0 < X := lt_of_le_of_ne HX (Ne.symm hne)
  rcases HK.lt_or_eq with hK | hK
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hX hK) Hr1
    have := Hle N
    have : K * r ^ N < X := by
      calc K * r ^ N < K * (X / K) := mul_lt_mul_of_pos_left hN hK
        _ = X := by field_simp
    linarith
  · have := Hle 1; rw [← hK] at this; linarith

/-- ORACLE: spectral-theory/CTaylorRem.v : Csum_zero. -/
theorem Csum_zero (n : ℕ) : ∑ _k ∈ range n, (0 : ℂ) = 0 := sum_const_zero

/-- ORACLE: spectral-theory/CTaylorRem.v : distrib. -/
theorem distrib (a b : ℂ) (g : ℕ → ℂ) (n : ℕ) :
    a * (∑ k ∈ range n, g k) * b = ∑ k ∈ range n, a * g k * b := by
  rw [mul_sum, sum_mul]

section TaylorRem

variable (Rr : ℝ) (f : ℂ → ℂ) (w : ℂ)

theorem continuous_arc : Continuous (arc Rr) := by
  rw [arc_eq_circleMap]; exact continuous_circleMap 0 Rr

theorem continuous_arc' : Continuous (arc' Rr) := by
  rw [arc'_eq_deriv_circleMap]; exact Ccont_arc' Rr

theorem norm_arc {Rr : ℝ} (hR : 0 ≤ Rr) (u : ℝ) : ‖arc Rr u‖ = Rr := by
  rw [arc_eq_circleMap]; exact Cmod_arc Rr u hR

theorem norm_arc' {Rr : ℝ} (hR : 0 ≤ Rr) (u : ℝ) : ‖arc' Rr u‖ = Rr := by
  rw [arc'_eq_deriv_circleMap]; exact Cmod_arc' Rr u hR

/-- ORACLE: spectral-theory/CTaylorRem.v : arc_ne0. -/
theorem arc_ne0 {Rr : ℝ} (HR : 0 < Rr) (u : ℝ) : arc Rr u ≠ 0 := by
  intro h; have := norm_arc HR.le u; rw [h, norm_zero] at this; linarith

theorem norm_arc_sub_ge {Rr : ℝ} {w : ℂ} (HR : 0 < Rr) (u : ℝ) :
    Rr - ‖w‖ ≤ ‖arc Rr u - w‖ := by
  have := norm_sub_norm_le (arc Rr u) w; rw [norm_arc HR.le] at this; exact this

/-- ORACLE: spectral-theory/CTaylorRem.v : arcw_ne. -/
theorem arcw_ne {Rr : ℝ} {w : ℂ} (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (u : ℝ) : arc Rr u - w ≠ 0 := by
  intro h; have := norm_arc_sub_ge (w := w) HR u; rw [h, norm_zero] at this; linarith

/-- ORACLE: spectral-theory/CTaylorRem.v : arcpow_ne0. -/
theorem arcpow_ne0 {Rr : ℝ} (HR : 0 < Rr) (k : ℕ) (u : ℝ) : arc Rr u ^ k ≠ 0 :=
  pow_ne_zero k (arc_ne0 HR u)

/-! ### The integrand families -/

/-- ORACLE: spectral-theory/CTaylorRem.v : pki. The `a_k` integrand `f/z^{k+1} · z'`. -/
noncomputable def pki (k : ℕ) (u : ℝ) : ℂ := f (arc Rr u) * (arc Rr u ^ (k + 1))⁻¹ * arc' Rr u
/-- ORACLE: spectral-theory/CTaylorRem.v : cci. `w^k f/z^{k+1} · z'`. -/
noncomputable def cci (k : ℕ) (u : ℝ) : ℂ := f (arc Rr u) * tterm w (arc Rr u) k * arc' Rr u
/-- ORACLE: spectral-theory/CTaylorRem.v : rri. The remainder integrand. -/
noncomputable def rri (n : ℕ) (u : ℝ) : ℂ := f (arc Rr u) * trem w (arc Rr u) n * arc' Rr u
/-- ORACLE: spectral-theory/CTaylorRem.v : kki. The full Cauchy-kernel integrand. -/
noncomputable def kki (u : ℝ) : ℂ := f (arc Rr u) * (arc Rr u - w)⁻¹ * arc' Rr u

/-- ORACLE: spectral-theory/CTaylorRem.v : Cpow_arc_cont. -/
theorem Cpow_arc_cont (k : ℕ) : Continuous fun u => arc Rr u ^ k := (continuous_arc Rr).pow k

variable {Rr f w}

theorem continuous_f_arc (Hfcc : CcontC f) : Continuous fun u => f (arc Rr u) :=
  (Ccont_iff _).1 (Hfcc _ ((Ccont_iff _).2 (continuous_arc Rr)))

/-- ORACLE: spectral-theory/CTaylorRem.v : Hpki. -/
theorem Hpki (HR : 0 < Rr) (Hfcc : CcontC f) (k : ℕ) : Continuous (pki Rr f k) :=
  ((continuous_f_arc Hfcc).mul ((Cpow_arc_cont Rr (k + 1)).inv₀ fun u => arcpow_ne0 HR _ u)).mul
    (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CTaylorRem.v : Hcci. -/
theorem Hcci (HR : 0 < Rr) (Hfcc : CcontC f) (k : ℕ) : Continuous (cci Rr f w k) := by
  unfold cci tterm
  exact ((continuous_f_arc Hfcc).mul (continuous_const.mul
    ((Cpow_arc_cont Rr (k + 1)).inv₀ fun u => arcpow_ne0 HR _ u))).mul (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CTaylorRem.v : Hrri. -/
theorem Hrri (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (Hfcc : CcontC f) (n : ℕ) :
    Continuous (rri Rr f w n) := by
  unfold rri trem
  exact ((continuous_f_arc Hfcc).mul (continuous_const.mul
    (((Cpow_arc_cont Rr n).mul ((continuous_arc Rr).sub continuous_const)).inv₀
      fun u => mul_ne_zero (arcpow_ne0 HR _ u) (arcw_ne HR Hw u)))).mul (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CTaylorRem.v : Hkki. -/
theorem Hkki (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (Hfcc : CcontC f) : Continuous (kki Rr f w) :=
  ((continuous_f_arc Hfcc).mul (((continuous_arc Rr).sub continuous_const).inv₀
    fun u => arcw_ne HR Hw u)).mul (continuous_arc' Rr)

/-- ORACLE: spectral-theory/CTaylorRem.v : cci_pki. -/
theorem cci_pki (k : ℕ) (u : ℝ) : cci Rr f w k u = w ^ k * pki Rr f k u := by
  simp only [cci, pki, tterm]; ring

/-- ORACLE: spectral-theory/CTaylorRem.v : kki_split. -/
theorem kki_split (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (n : ℕ) (u : ℝ) :
    kki Rr f w u = ∑ k ∈ range n, cci Rr f w k u + rri Rr f w n u := by
  simp only [kki, cci, rri]
  rw [kernel_geom w (arc Rr u) n (arc_ne0 HR u) (arcw_ne HR Hw u), ← distrib]
  ring

/-- ORACLE: spectral-theory/CTaylorRem.v : kki_cauchy. `∫₀^{2π} kki = 2πi · f(w)`. -/
theorem kki_cauchy (HR : 0 < Rr) (Hfhol : ∀ z, ∃ d, HasDerivAt f d z) (Hfcc : CcontC f)
    (Hw : ‖w‖ < Rr) : ∫ u in (0 : ℝ)..2 * Real.pi, kki Rr f w u = ⟨0, 2 * Real.pi⟩ * f w := by
  obtain ⟨dw, Hdw⟩ := Hfhol w
  rw [← CCauchyFull.cauchy_interior f Rr w dw Hfhol Hdw HR Hw,
    pathint_eq ((Ccont_iff _).2 (Hkki HR Hw Hfcc))]
  rfl

/-- ORACLE: spectral-theory/CTaylorRem.v : taylor_remainder.
`2πi f(w) = Σ_{k<n} ∫ cci k + ∫ rri n`. -/
theorem taylor_remainder (HR : 0 < Rr) (Hfhol : ∀ z, ∃ d, HasDerivAt f d z)
    (Hfcc : CcontC f) (Hw : ‖w‖ < Rr) (n : ℕ) :
    (⟨0, 2 * Real.pi⟩ : ℂ) * f w =
      ∑ k ∈ range n, (∫ u in (0 : ℝ)..2 * Real.pi, cci Rr f w k u)
        + ∫ u in (0 : ℝ)..2 * Real.pi, rri Rr f w n u := by
  rw [← kki_cauchy HR Hfhol Hfcc Hw, ← CTaylor.Cintf_Csum _ n (Hcci HR Hfcc),
    ← intervalIntegral.integral_add
      ((CTaylor.Ccont_Csum _ (Hcci HR Hfcc) n).intervalIntegrable _ _)
      ((Hrri HR Hw Hfcc n).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun u _ => kki_split HR Hw n u

theorem rri_bound (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (n : ℕ) (Mf : ℝ)
    (Hbd : ∀ u, ‖f (arc Rr u)‖ ≤ Mf) (u : ℝ) :
    ‖rri Rr f w n u‖ ≤ Mf * Rr / (Rr - ‖w‖) * (‖w‖ / Rr) ^ n := by
  have hd : 0 < Rr - ‖w‖ := by linarith
  have HB := norm_arc_sub_ge (w := w) HR u
  have hB : 0 < ‖arc Rr u - w‖ := hd.trans_le HB
  have hRn : 0 < Rr ^ n := pow_pos HR n
  have hwn : 0 ≤ ‖w‖ ^ n := by positivity
  have hA := Hbd u
  have hA0 := norm_nonneg (f (arc Rr u))
  simp only [rri, trem]
  rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_mul, norm_pow, norm_pow, norm_arc HR.le,
    norm_arc' HR.le, div_pow]
  have key : ‖w‖ ^ n * (Rr ^ n * ‖arc Rr u - w‖)⁻¹ ≤ ‖w‖ ^ n * (Rr ^ n * (Rr - ‖w‖))⁻¹ := by
    gcongr
  have hM : 0 ≤ Mf := hA0.trans hA
  calc ‖f (arc Rr u)‖ * (‖w‖ ^ n * (Rr ^ n * ‖arc Rr u - w‖)⁻¹) * Rr
      ≤ Mf * (‖w‖ ^ n * (Rr ^ n * (Rr - ‖w‖))⁻¹) * Rr := by gcongr
    _ = Mf * Rr / (Rr - ‖w‖) * (‖w‖ ^ n / Rr ^ n) := by field_simp

/-- ORACLE: spectral-theory/CTaylorRem.v : rem_ML.
`|∫ rri n| ≤ 2 (M R/(R − |w|) (|w|/R)ⁿ)(2π − 0)`. -/
theorem rem_ML (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (n : ℕ) (Mf : ℝ) (_HMf : 0 ≤ Mf)
    (Hbd : ∀ u, ‖f (arc Rr u)‖ ≤ Mf) :
    ‖∫ u in (0 : ℝ)..2 * Real.pi, rri Rr f w n u‖
      ≤ 2 * (Mf * Rr / (Rr - ‖w‖) * (‖w‖ / Rr) ^ n) * (2 * Real.pi - 0) :=
  Cintf_ML _ 0 (2 * Real.pi) _ (by positivity) fun u _ _ => rri_bound HR Hw n Mf Hbd u

/-- `rem_ML` without the factor `2`. -/
theorem rem_ML_sharp (HR : 0 < Rr) (Hw : ‖w‖ < Rr) (n : ℕ) (Mf : ℝ)
    (Hbd : ∀ u, ‖f (arc Rr u)‖ ≤ Mf) :
    ‖∫ u in (0 : ℝ)..2 * Real.pi, rri Rr f w n u‖
      ≤ (Mf * Rr / (Rr - ‖w‖) * (‖w‖ / Rr) ^ n) * (2 * Real.pi - 0) :=
  Cintf_ML_sharp _ 0 (2 * Real.pi) _ (by positivity) fun u _ _ => rri_bound HR Hw n Mf Hbd u

theorem norm_two_pi_I : ‖(⟨0, 2 * Real.pi⟩ : ℂ)‖ = 2 * Real.pi := by
  have : (⟨0, 2 * Real.pi⟩ : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

/-- ORACLE: spectral-theory/CTaylorRem.v : taylor_center_zero.
(B4, centre form) If every Taylor coefficient `a_k = ∫₀^{2π} pki k` vanishes, `f(w) = 0`. -/
theorem taylor_center_zero (HR : 0 < Rr) (Hfhol : ∀ z, ∃ d, HasDerivAt f d z)
    (Hfcc : CcontC f) (Hw : ‖w‖ < Rr)
    (Hfbd : ∃ Mf, 0 ≤ Mf ∧ ∀ u, ‖f (arc Rr u)‖ ≤ Mf)
    (Hak : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, pki Rr f k u = 0) : f w = 0 := by
  obtain ⟨Mf, HMf, Hbd⟩ := Hfbd
  have Hcci0 : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, cci Rr f w k u = 0 := by
    intro k
    simp only [cci_pki]
    exact (intervalIntegral.integral_const_mul (w ^ k) (pki Rr f k)).trans
      (by erw [Hak k, mul_zero])
  have Hfw : ∀ n, (⟨0, 2 * Real.pi⟩ : ℂ) * f w = ∫ u in (0 : ℝ)..2 * Real.pi, rri Rr f w n u := by
    intro n; rw [taylor_remainder HR Hfhol Hfcc Hw n]; simp [Hcci0]
  have hd : 0 < Rr - ‖w‖ := by linarith
  have hpi := Real.pi_pos
  have Hbound : ∀ n : ℕ, 2 * Real.pi * ‖f w‖
      ≤ (2 * (Mf * Rr / (Rr - ‖w‖)) * (2 * Real.pi)) * (‖w‖ / Rr) ^ n := by
    intro n
    have h := rem_ML HR Hw n Mf HMf Hbd
    rw [← Hfw n, norm_mul, norm_two_pi_I] at h
    linarith
  have Hzero := le_all_pow_zero _ _ _ (by positivity) (by positivity)
    ((div_lt_one HR).2 Hw) (by positivity) Hbound
  have : ‖f w‖ = 0 := by
    rcases mul_eq_zero.1 Hzero with h | h
    · linarith
    · exact h
  exact norm_eq_zero.1 this

end TaylorRem

/-! ## Beyond Rocq: the coefficients, and the honest B4 -/

/-- `a_k` is the circle integral `∮_{|z|=R} f(z)/z^{k+1} dz`. -/
theorem pki_integral_eq_circleIntegral {Rr : ℝ} {f : ℂ → ℂ} (HR : 0 < Rr) (Hfcc : CcontC f)
    (k : ℕ) : ∫ u in (0 : ℝ)..2 * Real.pi, pki Rr f k u
      = ∮ z in C(0, Rr), (1 / (z - 0) ^ (k + 1)) • f z := by
  have h := pathint_arc_eq_circleIntegral Rr (fun z => (1 / (z - 0) ^ (k + 1)) • f z)
    (by
      have := Hpki HR Hfcc k
      refine this.congr fun u => ?_
      simp only [pki, sub_zero, smul_eq_mul]; ring)
  rw [← h, pathint_eq]
  · refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [pki, sub_zero, smul_eq_mul]; ring
  · refine (Ccont_iff _).2 ((Hpki HR Hfcc k).congr fun u => ?_)
    simp only [pki, sub_zero, smul_eq_mul]; ring

/-- **The Taylor coefficient `a_k` is `2πi/k! · f^{(k)}(0)`** for entire `f`. -/
theorem pki_integral_eq_iteratedDeriv {Rr : ℝ} {f : ℂ → ℂ} (HR : 0 < Rr)
    (hf : Differentiable ℂ f) (k : ℕ) :
    ∫ u in (0 : ℝ)..2 * Real.pi, pki Rr f k u
      = 2 * Real.pi * I / k.factorial * iteratedDeriv k f 0 := by
  rw [pki_integral_eq_circleIntegral HR (CcontC_of_continuous hf.continuous),
    hf.differentiableOn.circleIntegral_one_div_sub_center_pow_smul HR k, smul_eq_mul]

/-- Honest `taylor_center_zero`: only `Differentiable ℂ f` and `|w| < R`. -/
theorem taylor_center_zero_honest {Rr : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hf : Differentiable ℂ f) (Hw : ‖w‖ < Rr)
    (Hak : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, pki Rr f k u = 0) : f w = 0 := by
  have HR : 0 < Rr := (norm_nonneg w).trans_lt Hw
  have hc : Continuous fun u => f (arc Rr u) := hf.continuous.comp (continuous_arc Rr)
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hc.norm.continuousOn
  refine taylor_center_zero HR (fun z => ⟨_, (hf z).hasDerivAt⟩)
    (CcontC_of_continuous hf.continuous) Hw ⟨max Mf 0, le_max_right _ _, fun u => ?_⟩ Hak
  have hper : arc Rr u = arc Rr (toIcoMod Real.two_pi_pos 0 u) := by
    have := (periodic_circleMap (0 : ℂ) Rr).sub_zsmul_eq (x := u) (toIcoDiv Real.two_pi_pos 0 u)
    rw [arc_eq_circleMap, toIcoMod, this]
  have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 u
  rw [zero_add] at hm
  have := hMf _ ⟨hm.1, hm.2.le⟩
  rw [norm_norm] at this
  rw [hper]; exact this.trans (le_max_left _ _)

/-- **Honest B4 for entire functions**: if every Taylor coefficient `a_k` (on any circle of
radius `R > 0`) vanishes, then `f = 0` everywhere (identity theorem). -/
theorem eq_zero_of_taylor_coeffs_zero {Rr : ℝ} {f : ℂ → ℂ} (HR : 0 < Rr)
    (hf : Differentiable ℂ f) (Hak : ∀ k, ∫ u in (0 : ℝ)..2 * Real.pi, pki Rr f k u = 0) :
    f = 0 := by
  have hball : ∀ z ∈ Metric.ball (0 : ℂ) Rr, f z = 0 := fun z hz =>
    taylor_center_zero_honest hf (by simpa using hz) Hak
  have hev : f =ᶠ[𝓝 0] 0 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 HR) fun z hz => hball z hz
  have hA : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hev
  exact funext fun z => this (Set.mem_univ z)

end TDLean.Spectral.CTaylorRem
