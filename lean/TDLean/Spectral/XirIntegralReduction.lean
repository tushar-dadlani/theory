/-
  TDLean.Spectral.XirIntegralReduction

  ORACLE: spectral-theory/XirIntegralReduction.v

  WHAT THE ROCQ FILE PROVES. With `crit t = ½ + t i`, `xir t = Re XiC(crit t)`
  (`CoherenceSingularity`) and `TC` the entire θ-tail integral (`ThetaTailEntire.TC`):
  `crit t · (crit t − 1) = −(¼ + t²)` (`crit_quad`), hence
  `xir t = ½ − (¼ + t²)/2 · (Re TC(crit t) + Re TC(1 − crit t))` (`xir_reduction`); the real
  parts of the two kernels agree pointwise (`Re_wkerC_mirror`, `cos` is even), so
  `Re TC(1 − crit t) = Re TC(crit t)` (`ReTC_mirror`) and
  `xir t = ½ − (¼ + t²) · Re TC(crit t)` (`xir_reduction'`). All 5 Rocq results are ported.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `wkerC_conj`, `TC_conj`: `TC z̄ = conj (TC z)` (the kernel has a positive real base and a
    real `ψ`); since `1 − crit t = conj (crit t)`, `TC (1 − crit t) = conj (TC (crit t))`
    (`TC_mirror`), which is the exact form of `ReTC_mirror`.
  * `TC_crit_eq_mellinTail`: `TC (crit t) = M(−¾ + (t/2) i)` with `M = TDLean.FE.mellinTail`;
    hence `xir = TDLean.FE.Zline` (`xir_eq_Zline`): `xir_reduction'` is the repository's
    definition of `Z`, and `xir t = Ξ(t)` is already `CoherenceSingularity.xir_eq_xi`.
  * `ReTC_crit_integral`: `Re TC(crit t) = ∫₁^∞ ψ(u) u^{−3/4} cos((t/2) log u) du` (the
    "next brick" that the Rocq header announces but does not prove).

  FINDINGS. All true as stated, nothing vacuous. The reduction is algebra plus the evenness
  of `cos`; it locates no zero of `xir` (or of `ξ`). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.CoherenceSingularity
import TDLean.Spectral.ThetaTailEntire
import TDLean.Spectral.RiemannPsi
import TDLean.Spectral.CPowBase
import TDLean.Spectral.CBaseDeriv2
import TDLean.Spectral.MellinElem
import TDLean.Spectral.CImproperIntegral
import TDLean.FE.CriticalFormula
import TDLean.Zeta.Conj

namespace TDLean.Spectral.XirIntegralReduction

open Complex MeasureTheory Set
open TDLean.Spectral.RiemannXiEntire (XiC XiC_eq)
open TDLean.Spectral.CoherenceSingularity (crit crit_eq xir XiC_crit_eq)
open TDLean.Spectral.ThetaTailEntire (wkerC TC)
open TDLean.Spectral.MellinElem (clamp clamp_pos clamp_id)
open TDLean.Spectral.RiemannPsi (Psi)

local notation "cj" => starRingEnd ℂ

/-- ORACLE: spectral-theory/XirIntegralReduction.v : crit_quad.
`z (z − 1) = −(¼ + t²)` on `z = ½ + t i`. -/
theorem crit_quad (t : ℝ) : crit t * (crit t - 1) = ((-(4⁻¹ + t ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [crit, Complex.mul_re, Complex.mul_im, -Complex.ofReal_pow] <;> ring

/-- ORACLE: spectral-theory/XirIntegralReduction.v : xir_reduction.
`xir t = ½ − (¼ + t²)/2 · (Re TC(½ + it) + Re TC(1 − (½ + it)))`. -/
theorem xir_reduction (t : ℝ) :
    xir t = 2⁻¹ - (4⁻¹ + t ^ 2) / 2 * ((TC (crit t)).re + (TC (1 - crit t)).re) := by
  have h : XiC (crit t) = 1 / 2 + 1 / 2 * (crit t * (crit t - 1)) *
      (TC (crit t) + TC (1 - crit t)) := by rw [XiC_eq]; ring
  rw [crit_quad] at h
  have h2 : XiC (crit t) = ((2⁻¹ : ℝ) : ℂ) +
      ((-(4⁻¹ + t ^ 2) / 2 : ℝ) : ℂ) * (TC (crit t) + TC (1 - crit t)) := by
    rw [h]; push_cast; ring
  rw [xir, h2, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.add_re]
  ring

/-- `1 − crit t = conj (crit t)`. -/
theorem one_sub_crit (t : ℝ) : 1 - crit t = cj (crit t) := by
  apply Complex.ext <;> simp [crit]; norm_num

/-- The kernel commutes with conjugation: `wkerC z̄ u = conj (wkerC z u)`. -/
theorem wkerC_conj (z : ℂ) (u : ℝ) : wkerC (cj z) u = cj (wkerC z u) := by
  rw [wkerC, wkerC, map_mul, Complex.conj_ofReal, TDLean.Zeta.conj_cpow_ofReal_pos (clamp_pos u)]
  congr 2
  rw [map_sub, map_div₀, map_one, map_ofNat]

/-- `TC z̄ = conj (TC z)`. -/
theorem TC_conj (z : ℂ) : TC (cj z) = cj (TC z) := by
  rw [TC, TC]
  simp_rw [wkerC_conj]
  exact integral_conj

/-- ORACLE: spectral-theory/XirIntegralReduction.v : Re_wkerC_mirror.
`Re wkerC(1 − crit t) u = Re wkerC(crit t) u`. -/
theorem Re_wkerC_mirror (t u : ℝ) : (wkerC (1 - crit t) u).re = (wkerC (crit t) u).re := by
  rw [one_sub_crit, wkerC_conj, Complex.conj_re]

/-- Exact form of `ReTC_mirror`: `TC (1 − crit t) = conj (TC (crit t))`. -/
theorem TC_mirror (t : ℝ) : TC (1 - crit t) = cj (TC (crit t)) := by
  rw [one_sub_crit, TC_conj]

/-- ORACLE: spectral-theory/XirIntegralReduction.v : ReTC_mirror.
`Re TC(1 − crit t) = Re TC(crit t)`. -/
theorem ReTC_mirror (t : ℝ) : (TC (1 - crit t)).re = (TC (crit t)).re := by
  rw [TC_mirror, Complex.conj_re]

/-- ORACLE: spectral-theory/XirIntegralReduction.v : xir_reduction'.
`xir t = ½ − (¼ + t²) · Re TC(½ + it)`. -/
theorem xir_reduction' (t : ℝ) : xir t = 2⁻¹ - (4⁻¹ + t ^ 2) * (TC (crit t)).re := by
  rw [xir_reduction, ReTC_mirror]; ring

/-- `TC (½ + it) = M(−¾ + (t/2) i)` with `M = TDLean.FE.mellinTail`. -/
theorem TC_crit_eq_mellinTail (t : ℝ) :
    TC (crit t) = TDLean.FE.mellinTail (-3 / 4 + ((t / 2 : ℝ) : ℂ) * I) := by
  rw [ThetaTailEntire.TC_eq_mellinTail, crit_eq]
  congr 1
  push_cast; ring

/-- **`xir` is the repository's `Z`** (`TDLean.FE.Zline`): `xir_reduction'` is its
definition. -/
theorem xir_eq_Zline : xir = TDLean.FE.Zline := by
  funext t
  rw [xir_reduction', TC_crit_eq_mellinTail, TDLean.FE.Zline]
  ring

/-- The real-integral form of `Re TC(½ + it)`:
`∫₁^∞ ψ(u) u^{−3/4} cos((t/2) log u) du`. -/
theorem ReTC_crit_integral (t : ℝ) :
    (TC (crit t)).re =
      ∫ u in Ioi (1 : ℝ), Psi u * (u ^ (-3 / 4 : ℝ) * Real.cos (t / 2 * Real.log u)) := by
  rw [TC, ← reCLM_apply, ← (reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm
    (ThetaTailEntire.integrableOn_wkerC _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu1 : 1 ≤ u := le_of_lt (mem_Ioi.mp hu)
  have hu0 : 0 < u := by linarith
  simp only [reCLM_apply, wkerC, clamp_id u hu1]
  have hw : crit t / 2 - 1 = ((-3 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    rw [crit_eq]; push_cast; ring
  rw [hw, Complex.re_ofReal_mul, Complex.cpow_add _ _ (by exact_mod_cast hu0.ne'),
    ← Complex.ofReal_cpow hu0.le]
  rw [Complex.re_ofReal_mul]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu0.ne'), ← Complex.ofReal_log hu0.le,
    Complex.exp_re]
  simp only [ofReal_div, ofReal_ofNat, mul_re, ofReal_re, div_ofNat_re, I_re, mul_zero,
    div_ofNat_im, ofReal_im, zero_div, I_im, mul_one, sub_self, mul_im, add_zero, zero_mul,
    Real.exp_zero, one_mul, mul_eq_mul_left_iff]
  left; ring_nf

end TDLean.Spectral.XirIntegralReduction
