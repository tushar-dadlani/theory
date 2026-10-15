/-
  TDLean.Spectral.ZetaNeg19

  ORACLE: spectral-theory/ZetaNeg19.v

  WHAT THE ROCQ FILE PROVES. `ζ(−19) = 174611/6600` for the real extension
  `XiTwoSided.zeta_ext`. The two-sided functional equation at `s = 20`
  (`XiTwoSided.two_sided_reflection`) reads
  `π^{−10} Γ(10) ζ(20) = π^{19/2} GamH(−19/2) zeta_ext(−19)`; with `Γ(10) = 362880`
  (`Gam_10`), `ζ(20) = 174611π²⁰/1531329465290625` (`BaselZeta20Value.zeta_cont_20`),
  `GamH(−19/2) = (1024/654729075) Γ(1/2)` (`GamH_neg_19half`, via `GamN_neg19half`) and
  `Γ(1/2) = π^{1/2}`, the powers of `π` cancel (`zeta_neg19`, conditional on
  `Γ(1/2) = π^{1/2}`; `zeta_ext_neg19`, unconditional via `GammaHalf.Gam_half_Rpower`).
  `not_nonpos_int_neg19half` is the pole side condition. All 6 Rocq results are ported.

  TRANSCRIPTION. As in `ZetaNeg17`: Lean's `GamN`, `GamH`, `Gam` carry no positivity
  witnesses; the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg19`: `TDLean.FE.zetaFE (−19) = 174611/6600` for the repository's continued `ζ`.
  * `zeta_ext_neg19_bernoulli`: `ζ(−19) = −B₂₀/20`, with mathlib's `bernoulli 20 = −174611/330`
    (`bernoulli'_twenty`, computed here from `ZetaNeg17.bernoulli'_eighteen`).
  * `Gam_10_Gamma`: `Real.Gamma 10 = 362880`; `GamH_neg_19half_Gamma`:
    `Γ(−19/2) = (1024/654729075)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg19` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaNeg17
import TDLean.Spectral.BaselZeta20Value

namespace TDLean.Spectral.ZetaNeg19

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-- ORACLE: spectral-theory/ZetaNeg19.v : Gam_10. `Γ(10) = 362880`. -/
theorem Gam_10 (_H : (0 : ℝ) < 10) : Gam 10 = 362880 := by
  rw [show (10 : ℝ) = 9 + 1 by norm_num, GammaRecur.Gam_recur 9 (by norm_num),
    ZetaNeg17.Gam_9 (by norm_num)]
  ring

/-- Beyond Rocq: `Γ(10) = 362880` for mathlib's `Real.Gamma`. -/
theorem Gam_10_Gamma : Real.Gamma 10 = 362880 := by
  rw [← Gam_eq_Gamma 10 (by norm_num), Gam_10 (by norm_num)]

/-- ORACLE: spectral-theory/ZetaNeg19.v : GamN_neg19half.
`GamN (−19/2) 10 = (1024/654729075) Γ(1/2)`. -/
theorem GamN_neg19half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(19 / 2 : ℝ) + ((10 : ℕ) : ℝ)) :
    GamN (-(19 / 2)) 10 = 1024 / 654729075 * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(19 / 2 : ℝ) + ((10 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaNeg19.v : GamH_neg_19half.
`GamH (−19/2) = (1024/654729075) Γ(1/2)`. -/
theorem GamH_neg_19half (Hh : (0 : ℝ) < 1 / 2) :
    GamH (-(19 / 2)) = 1024 / 654729075 * Gam (1 / 2) := by
  have H10 : 0 < -(19 / 2 : ℝ) + ((10 : ℕ) : ℝ) := by norm_num
  rw [ZetaNeg3.GamH_eq_GamN _ 10 H10, GamN_neg19half Hh H10]

/-- Beyond Rocq: `Γ(−19/2) = (1024/654729075)√π` (mathlib's `Γ`). -/
theorem GamH_neg_19half_Gamma : Real.Gamma (-(19 / 2)) = 1024 / 654729075 * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_19half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg19.v : not_nonpos_int_neg19half.
`−19/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg19half : not_nonpos_int (-(19 / 2)) := by
  intro n h
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | m
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- ORACLE: spectral-theory/ZetaNeg19.v : zeta_neg19.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg19`). -/
theorem zeta_neg19 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-19) = 174611 / 6600 := by
  have HR := XiTwoSided.two_sided_reflection 20 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (20 : ℝ)) / 2 = -(19 / 2) by norm_num]
                      exact not_nonpos_int_neg19half)
  rw [BaselZeta20Value.zeta_cont_20 (by norm_num) (by norm_num),
    show (20 : ℝ) / 2 = 10 by norm_num, Gam_10 (by norm_num),
    show (1 - (20 : ℝ)) / 2 = -(19 / 2) by norm_num, show (1 : ℝ) - 20 = -19 by norm_num,
    GamH_neg_19half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h10 : π ^ (-(10 : ℝ)) = (π ^ 10)⁻¹ := by
    rw [rpow_neg hpi.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h192 : π ^ (19 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 10 := by
    rw [← rpow_add hpi, show (19 / 2 + 1 / 2 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h10] at HR
  have HR' : 362880 * 174611 * π ^ 10 / 1531329465290625
      = 1024 / 654729075 * π ^ 10 * zeta_ext (-19) := by
    have hp10 : π ^ 10 ≠ 0 := by positivity
    calc 362880 * 174611 * π ^ 10 / 1531329465290625
          = (π ^ 10)⁻¹ * 362880 * (174611 * π ^ 20 / 1531329465290625) := by
          field_simp
      _ = π ^ (19 / 2 : ℝ) * (1024 / 654729075 * π ^ (1 / 2 : ℝ)) * zeta_ext (-19) := HR
      _ = 1024 / 654729075 * (π ^ (19 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-19) := by
          ring
      _ = _ := by rw [h192]
  have hp10 : 0 < π ^ 10 := by positivity
  have : π ^ 10 * (zeta_ext (-19) - 174611 / 6600) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp10.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg19.v : zeta_ext_neg19.
**`ζ(−19) = 174611/6600`**, unconditionally. -/
theorem zeta_ext_neg19 : zeta_ext (-19) = 174611 / 6600 :=
  zeta_neg19 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−19) = 174611/6600` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg19 : TDLean.FE.zetaFE (-19) = ((174611 / 6600 : ℝ) : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-19)
  rw [zeta_ext_neg19] at h
  push_cast at h ⊢
  exact h.symm

/-- `B'₁₉ = 0`. -/
theorem bernoulli'_nineteen : bernoulli' 19 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    ZetaNeg11.bernoulli'_eleven, ZetaNeg11.bernoulli'_twelve, ZetaNeg13.bernoulli'_thirteen,
    ZetaNeg13.bernoulli'_fourteen, ZetaNeg15.bernoulli'_fifteen, ZetaNeg15.bernoulli'_sixteen,
    ZetaNeg17.bernoulli'_seventeen, ZetaNeg17.bernoulli'_eighteen]

/-- `B'₂₀ = −174611/330`. -/
theorem bernoulli'_twenty : bernoulli' 20 = -(174611 / 330) := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    ZetaNeg11.bernoulli'_eleven, ZetaNeg11.bernoulli'_twelve, ZetaNeg13.bernoulli'_thirteen,
    ZetaNeg13.bernoulli'_fourteen, ZetaNeg15.bernoulli'_fifteen, ZetaNeg15.bernoulli'_sixteen,
    ZetaNeg17.bernoulli'_seventeen, ZetaNeg17.bernoulli'_eighteen, bernoulli'_nineteen]

/-- `ζ(−19) = −B₂₀/20`, with mathlib's Bernoulli number `B₂₀ = −174611/330`. -/
theorem zeta_ext_neg19_bernoulli : zeta_ext (-19) = -((bernoulli 20 : ℚ) : ℝ) / 20 := by
  rw [zeta_ext_neg19, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_twenty]
  norm_num

end TDLean.Spectral.ZetaNeg19
