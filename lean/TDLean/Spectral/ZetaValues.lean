/-
  TDLean.Spectral.ZetaValues

  ORACLE: spectral-theory/ZetaValues.v

  (Ported from scratch: mathlib's `Mathlib.NumberTheory.ZetaValues` is banned; the Basel value
  comes from the repository's `Ell2Basel`/`BaselZeta` development.)

  WHAT THE ROCQ FILE PROVES.
  * `zeta_cont_2`: `zeta_cont 2 = π²/6`, from `ZetaCompleted.zeta_hookup` and
    `Ell2Basel.zeta2_value` (with the index shift `Un_cv_shift_S`, `dzeta_eq_Zpart`).
  * `GamH_neg_half`: `GamH (−1/2) = −2 Γ(1/2)` (`not_nonpos_int_neg_half`, `GamN_FE`).
  * `zeta_neg1`: **conditional**: if `Γ(1/2) = π^{1/2}` then `zeta_ext (−1) = −1/12`, from the
    two-sided reflection at `s = 2` and `Γ(1) = 1`.
  All 3 lemmas and 2 theorems are ported with their names.

  BEYOND ROCQ.
  * The hypothesis of `zeta_neg1` is discharged (`Gam_half`: `Γ(1/2) = π^{1/2}`, from
    mathlib's Gaussian integral `Real.Gamma_one_half_eq`), so `zeta_ext (−1) = −1/12`
    unconditionally (`zeta_ext_neg1`), and so is the repository's continued `ζ`:
    `TDLean.FE.zetaFE (−1) = −1/12` (`zetaFE_neg1`).
  * `zetaFE_two`: `TDLean.FE.zetaFE 2 = π²/6`, and `zetaSeries_two_re`.
  * `zeta_neg1_eq_neg_zeta2_div`: the reflection identity in the form `ζ(−1) = −ζ(2)/(2π²)`.

  FINDINGS. All true as stated. `zeta_neg1` is conditional on `Γ(1/2) = √π` in Rocq (the file
  says so); that hypothesis is a theorem here. The Rocq witnesses `0 < 2`, `2 ≠ 1`, `0 < 1/2`
  are unused proofs. `ζ(0) = −1/2` is not in this file (see `ZetaZero`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.XiTwoSided
import TDLean.Spectral.Ell2Basel
import TDLean.Spectral.GammaOne
import TDLean.Spectral.HagedornTransition
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace TDLean.Spectral.ZetaValues

open Real Filter Topology
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext zeta_ext_eq_zetaFE)

/-! ## `ζ(2) = π²/6` -/

/-- ORACLE: spectral-theory/ZetaValues.v : Un_cv_shift_S. -/
theorem Un_cv_shift_S (a : ℕ → ℝ) (L : ℝ) (h : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun n => a (n + 1)) atTop (𝓝 L) :=
  h.comp (tendsto_add_atTop_nat 1)

/-- ORACLE: spectral-theory/ZetaValues.v : zeta_cont_2. `ζ(2) = π²/6`. -/
theorem zeta_cont_2 (_Hs0 : (0 : ℝ) < 2) (_Hs1 : (2 : ℝ) ≠ 1) : zeta_cont 2 = π ^ 2 / 6 := by
  have h1 := ZetaCompleted.zeta_hookup 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 : Tendsto (HagedornTransition.Zpart 2) atTop (𝓝 (π ^ 2 / 6)) :=
    (Un_cv_shift_S _ _ Ell2Basel.zeta2_value).congr fun M => Ell2ZetaCont.dzeta_eq_Zpart 2 M
  exact tendsto_nhds_unique h1 h2

/-- `ζ(2) = π²/6` for the repository's continued `ζ`. -/
theorem zetaFE_two : TDLean.FE.zetaFE 2 = ((π ^ 2 / 6 : ℝ) : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE 2
  rw [XiTwoSided.zeta_ext_agree 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    zeta_cont_2 (by norm_num) (by norm_num)] at h
  rw [h]; norm_num

/-! ## `Γ(−1/2)` -/

/-- ORACLE: spectral-theory/ZetaValues.v : not_nonpos_int_neg_half. -/
theorem not_nonpos_int_neg_half : not_nonpos_int (-(1 / 2)) := by
  intro n h
  rcases n with _ | m
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- ORACLE: spectral-theory/ZetaValues.v : GamH_neg_half. `Γ(−1/2) = −2 Γ(1/2)`. -/
theorem GamH_neg_half (_Hh : (0 : ℝ) < 1 / 2) : GamH (-(1 / 2)) = -2 * Gam (1 / 2) := by
  rw [GamH_eq_Gamma, Gam_eq_Gamma _ (by norm_num)]
  have h := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at h
  rw [h]; ring

/-! ## `ζ(−1) = −1/12` -/

/-- ORACLE: spectral-theory/ZetaValues.v : zeta_neg1.
**Conditional in Rocq** on `Γ(1/2) = π^{1/2}` (discharged in `zeta_ext_neg1`). -/
theorem zeta_neg1 (_Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-1) = -(1 / 12) := by
  have HR := XiTwoSided.two_sided_reflection 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (2 : ℝ)) / 2 = -(1 / 2) by norm_num]
                      exact not_nonpos_int_neg_half)
  rw [zeta_cont_2 (by norm_num) (by norm_num), show (2 : ℝ) / 2 = 1 by norm_num,
    GammaOne.Gam_1, show (1 - (2 : ℝ)) / 2 = -(1 / 2) by norm_num,
    show (1 : ℝ) - 2 = -1 by norm_num, GamH_neg_half (by norm_num), HGh] at HR
  have hpi := pi_pos
  have hsq : π ^ (1 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π := by
    rw [← rpow_add hpi]; norm_num
  have hP1 : π ^ (-(1 : ℝ)) = π⁻¹ := by rw [rpow_neg hpi.le, rpow_one]
  rw [hP1, neg_neg] at HR
  -- HR : π⁻¹ * 1 * (π² / 6) = π^{1/2} * (−2 π^{1/2}) * ζ(−1)
  have HR' : π / 6 = -2 * π * zeta_ext (-1) := by
    rw [← hsq]
    calc π ^ (1 / 2 : ℝ) * π ^ (1 / 2 : ℝ) / 6 = π⁻¹ * 1 * (π ^ 2 / 6) := by
          rw [hsq]; field_simp
      _ = _ := by rw [HR]; ring
  field_simp at HR'
  nlinarith [HR', hpi]

/-- `Γ(1/2) = π^{1/2}` (mathlib's Gaussian integral), the hypothesis of `zeta_neg1`. -/
theorem Gam_half : Gam (1 / 2) = π ^ (1 / 2 : ℝ) := by
  rw [Gam_eq_Gamma _ (by norm_num), Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]

/-- **`ζ(−1) = −1/12`, unconditionally.** -/
theorem zeta_ext_neg1 : zeta_ext (-1) = -(1 / 12) := zeta_neg1 (by norm_num) Gam_half

/-- `ζ(−1) = −1/12` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg1 : TDLean.FE.zetaFE (-1) = -(1 / 12 : ℂ) := by
  have h := zeta_ext_eq_zetaFE (-1)
  rw [zeta_ext_neg1] at h
  push_cast at h
  exact h.symm

/-- The two values together, as the reflection relates them: `ζ(−1) = −ζ(2)/(2π²)`. -/
theorem zeta_neg1_eq_neg_zeta2_div : zeta_ext (-1) = -(zeta_cont 2) / (2 * π ^ 2) := by
  rw [zeta_ext_neg1, zeta_cont_2 (by norm_num) (by norm_num)]
  field_simp
  ring

end TDLean.Spectral.ZetaValues
