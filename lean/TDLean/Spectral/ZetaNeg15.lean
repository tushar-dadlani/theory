/-
  TDLean.Spectral.ZetaNeg15

  ORACLE: spectral-theory/ZetaNeg15.v

  WHAT THE ROCQ FILE PROVES. `ζ(−15) = 3617/8160` for the real extension `XiTwoSided.zeta_ext`.
  The two-sided functional equation at `s = 16` (`XiTwoSided.two_sided_reflection`) reads
  `π^{−8} Γ(8) ζ(16) = π^{15/2} GamH(−15/2) zeta_ext(−15)`; with `Γ(8) = 5040` (`Gam_8`),
  `ζ(16) = 3617π¹⁶/325641566250` (`BaselZeta16Value.zeta_cont_16`),
  `GamH(−15/2) = (256/2027025) Γ(1/2)` (`GamH_neg_15half`, via `GamN_neg15half`) and
  `Γ(1/2) = π^{1/2}`, the powers of `π` cancel (`zeta_neg15`, conditional on
  `Γ(1/2) = π^{1/2}`; `zeta_ext_neg15`, unconditional via `GammaHalf.Gam_half_Rpower`).
  `not_nonpos_int_neg15half` is the pole side condition. All 6 Rocq results are ported.

  TRANSCRIPTION. As in `ZetaNeg13`: Lean's `GamN`, `GamH`, `Gam` carry no positivity
  witnesses; the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg15`: `TDLean.FE.zetaFE (−15) = 3617/8160` for the repository's continued `ζ`.
  * `zeta_ext_neg15_bernoulli`: `ζ(−15) = −B₁₆/16`, with mathlib's `bernoulli 16 = −3617/510`
    (`bernoulli'_sixteen`, computed here from `ZetaNeg13.bernoulli'_fourteen`).
  * `Gam_8_Gamma`: `Real.Gamma 8 = 5040`; `GamH_neg_15half_Gamma`: `Γ(−15/2) = (256/2027025)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg15` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaNeg13
import TDLean.Spectral.BaselZeta16Value

namespace TDLean.Spectral.ZetaNeg15

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-- ORACLE: spectral-theory/ZetaNeg15.v : Gam_8. `Γ(8) = 5040`. -/
theorem Gam_8 (_H : (0 : ℝ) < 8) : Gam 8 = 5040 := by
  rw [show (8 : ℝ) = 7 + 1 by norm_num, GammaRecur.Gam_recur 7 (by norm_num),
    ZetaNeg13.Gam_7 (by norm_num)]
  ring

/-- Beyond Rocq: `Γ(8) = 5040` for mathlib's `Real.Gamma`. -/
theorem Gam_8_Gamma : Real.Gamma 8 = 5040 := by
  rw [← Gam_eq_Gamma 8 (by norm_num), Gam_8 (by norm_num)]

/-- ORACLE: spectral-theory/ZetaNeg15.v : GamN_neg15half.
`GamN (−15/2) 8 = (256/2027025) Γ(1/2)`. -/
theorem GamN_neg15half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(15 / 2 : ℝ) + ((8 : ℕ) : ℝ)) :
    GamN (-(15 / 2)) 8 = 256 / 2027025 * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(15 / 2 : ℝ) + ((8 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaNeg15.v : GamH_neg_15half.
`GamH (−15/2) = (256/2027025) Γ(1/2)`. -/
theorem GamH_neg_15half (Hh : (0 : ℝ) < 1 / 2) :
    GamH (-(15 / 2)) = 256 / 2027025 * Gam (1 / 2) := by
  have H8 : 0 < -(15 / 2 : ℝ) + ((8 : ℕ) : ℝ) := by norm_num
  rw [ZetaNeg3.GamH_eq_GamN _ 8 H8, GamN_neg15half Hh H8]

/-- Beyond Rocq: `Γ(−15/2) = (256/2027025)√π` (mathlib's `Γ`). -/
theorem GamH_neg_15half_Gamma : Real.Gamma (-(15 / 2)) = 256 / 2027025 * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_15half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg15.v : not_nonpos_int_neg15half.
`−15/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg15half : not_nonpos_int (-(15 / 2)) := by
  intro n h
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | m
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- ORACLE: spectral-theory/ZetaNeg15.v : zeta_neg15.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg15`). -/
theorem zeta_neg15 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-15) = 3617 / 8160 := by
  have HR := XiTwoSided.two_sided_reflection 16 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (16 : ℝ)) / 2 = -(15 / 2) by norm_num]
                      exact not_nonpos_int_neg15half)
  rw [BaselZeta16Value.zeta_cont_16 (by norm_num) (by norm_num),
    show (16 : ℝ) / 2 = 8 by norm_num, Gam_8 (by norm_num),
    show (1 - (16 : ℝ)) / 2 = -(15 / 2) by norm_num, show (1 : ℝ) - 16 = -15 by norm_num,
    GamH_neg_15half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h8 : π ^ (-(8 : ℝ)) = (π ^ 8)⁻¹ := by
    rw [rpow_neg hpi.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h152 : π ^ (15 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 8 := by
    rw [← rpow_add hpi, show (15 / 2 + 1 / 2 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h8] at HR
  have HR' : 5040 * 3617 * π ^ 8 / 325641566250 = 256 / 2027025 * π ^ 8 * zeta_ext (-15) := by
    have hp8 : π ^ 8 ≠ 0 := by positivity
    calc 5040 * 3617 * π ^ 8 / 325641566250
          = (π ^ 8)⁻¹ * 5040 * (3617 * π ^ 16 / 325641566250) := by
          field_simp
      _ = π ^ (15 / 2 : ℝ) * (256 / 2027025 * π ^ (1 / 2 : ℝ)) * zeta_ext (-15) := HR
      _ = 256 / 2027025 * (π ^ (15 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-15) := by ring
      _ = _ := by rw [h152]
  have hp8 : 0 < π ^ 8 := by positivity
  have : π ^ 8 * (zeta_ext (-15) - 3617 / 8160) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp8.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg15.v : zeta_ext_neg15.
**`ζ(−15) = 3617/8160`**, unconditionally. -/
theorem zeta_ext_neg15 : zeta_ext (-15) = 3617 / 8160 :=
  zeta_neg15 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−15) = 3617/8160` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg15 : TDLean.FE.zetaFE (-15) = ((3617 / 8160 : ℝ) : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-15)
  rw [zeta_ext_neg15] at h
  push_cast at h ⊢
  exact h.symm

/-- `B'₁₅ = 0`. -/
theorem bernoulli'_fifteen : bernoulli' 15 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    ZetaNeg11.bernoulli'_eleven, ZetaNeg11.bernoulli'_twelve, ZetaNeg13.bernoulli'_thirteen,
    ZetaNeg13.bernoulli'_fourteen]

/-- `B'₁₆ = −3617/510`. -/
theorem bernoulli'_sixteen : bernoulli' 16 = -3617 / 510 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    ZetaNeg11.bernoulli'_eleven, ZetaNeg11.bernoulli'_twelve, ZetaNeg13.bernoulli'_thirteen,
    ZetaNeg13.bernoulli'_fourteen, bernoulli'_fifteen]

/-- `ζ(−15) = −B₁₆/16`, with mathlib's Bernoulli number `B₁₆ = −3617/510`. -/
theorem zeta_ext_neg15_bernoulli : zeta_ext (-15) = -((bernoulli 16 : ℚ) : ℝ) / 16 := by
  rw [zeta_ext_neg15, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_sixteen]
  norm_num

end TDLean.Spectral.ZetaNeg15
