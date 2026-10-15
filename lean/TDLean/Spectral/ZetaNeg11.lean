/-
  TDLean.Spectral.ZetaNeg11

  ORACLE: spectral-theory/ZetaNeg11.v

  WHAT THE ROCQ FILE PROVES. `ζ(−11) = 691/32760` for the real extension `XiTwoSided.zeta_ext`.
  The two-sided functional equation at `s = 12` (`XiTwoSided.two_sided_reflection`) reads
  `π^{−6} Γ(6) ζ(12) = π^{11/2} GamH(−11/2) zeta_ext(−11)`; with `Γ(6) = 120` (`Gam_6`),
  `ζ(12) = 691π¹²/638512875` (`BaselZeta12Value.zeta_cont_12`),
  `GamH(−11/2) = (64/10395) Γ(1/2)` (`GamH_neg_11half`, via `GamN_neg11half`) and
  `Γ(1/2) = π^{1/2}`, the powers of `π` cancel (`zeta_neg11`, conditional on
  `Γ(1/2) = π^{1/2}`; `zeta_ext_neg11`, unconditional via `GammaHalf.Gam_half_Rpower`).
  `not_nonpos_int_neg11half` is the pole side condition. All 6 Rocq results are ported.

  TRANSCRIPTION. As in `ZetaNeg9`: Lean's `GamN`, `GamH`, `Gam` carry no positivity
  witnesses; the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg11`: `TDLean.FE.zetaFE (−11) = 691/32760` for the repository's continued `ζ`.
  * `zeta_ext_neg11_bernoulli`: `ζ(−11) = −B₁₂/12`, with mathlib's `bernoulli 12 = −691/2730`
    (`bernoulli'_twelve`, computed here from `ZetaNeg9.bernoulli'_ten`).
  * `Gam_6_Gamma`: `Real.Gamma 6 = 120`; `GamH_neg_11half_Gamma`: `Γ(−11/2) = (64/10395)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg11` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaNeg9
import TDLean.Spectral.BaselZeta12Value

namespace TDLean.Spectral.ZetaNeg11

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-- ORACLE: spectral-theory/ZetaNeg11.v : Gam_6. `Γ(6) = 120`. -/
theorem Gam_6 (_H : (0 : ℝ) < 6) : Gam 6 = 120 := by
  rw [show (6 : ℝ) = 5 + 1 by norm_num, GammaRecur.Gam_recur 5 (by norm_num),
    ZetaNeg9.Gam_5 (by norm_num)]
  ring

/-- Beyond Rocq: `Γ(6) = 120` for mathlib's `Real.Gamma`. -/
theorem Gam_6_Gamma : Real.Gamma 6 = 120 := by
  rw [← Gam_eq_Gamma 6 (by norm_num), Gam_6 (by norm_num)]

/-- ORACLE: spectral-theory/ZetaNeg11.v : GamN_neg11half.
`GamN (−11/2) 6 = (64/10395) Γ(1/2)`. -/
theorem GamN_neg11half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(11 / 2 : ℝ) + ((6 : ℕ) : ℝ)) :
    GamN (-(11 / 2)) 6 = 64 / 10395 * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(11 / 2 : ℝ) + ((6 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaNeg11.v : GamH_neg_11half.
`GamH (−11/2) = (64/10395) Γ(1/2)`. -/
theorem GamH_neg_11half (Hh : (0 : ℝ) < 1 / 2) :
    GamH (-(11 / 2)) = 64 / 10395 * Gam (1 / 2) := by
  have H6 : 0 < -(11 / 2 : ℝ) + ((6 : ℕ) : ℝ) := by norm_num
  rw [ZetaNeg3.GamH_eq_GamN _ 6 H6, GamN_neg11half Hh H6]

/-- Beyond Rocq: `Γ(−11/2) = (64/10395)√π` (mathlib's `Γ`). -/
theorem GamH_neg_11half_Gamma : Real.Gamma (-(11 / 2)) = 64 / 10395 * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_11half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg11.v : not_nonpos_int_neg11half.
`−11/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg11half : not_nonpos_int (-(11 / 2)) := by
  intro n h
  rcases n with _ | _ | _ | _ | _ | _ | m
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- ORACLE: spectral-theory/ZetaNeg11.v : zeta_neg11.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg11`). -/
theorem zeta_neg11 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-11) = 691 / 32760 := by
  have HR := XiTwoSided.two_sided_reflection 12 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (12 : ℝ)) / 2 = -(11 / 2) by norm_num]
                      exact not_nonpos_int_neg11half)
  rw [BaselZeta12Value.zeta_cont_12 (by norm_num) (by norm_num),
    show (12 : ℝ) / 2 = 6 by norm_num, Gam_6 (by norm_num),
    show (1 - (12 : ℝ)) / 2 = -(11 / 2) by norm_num, show (1 : ℝ) - 12 = -11 by norm_num,
    GamH_neg_11half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h6 : π ^ (-(6 : ℝ)) = (π ^ 6)⁻¹ := by
    rw [rpow_neg hpi.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h112 : π ^ (11 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 6 := by
    rw [← rpow_add hpi, show (11 / 2 + 1 / 2 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h6] at HR
  have HR' : 120 * 691 * π ^ 6 / 638512875 = 64 / 10395 * π ^ 6 * zeta_ext (-11) := by
    have hp6 : π ^ 6 ≠ 0 := by positivity
    calc 120 * 691 * π ^ 6 / 638512875 = (π ^ 6)⁻¹ * 120 * (691 * π ^ 12 / 638512875) := by
          field_simp
      _ = π ^ (11 / 2 : ℝ) * (64 / 10395 * π ^ (1 / 2 : ℝ)) * zeta_ext (-11) := HR
      _ = 64 / 10395 * (π ^ (11 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-11) := by ring
      _ = _ := by rw [h112]
  have hp6 : 0 < π ^ 6 := by positivity
  have : π ^ 6 * (zeta_ext (-11) - 691 / 32760) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp6.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg11.v : zeta_ext_neg11.
**`ζ(−11) = 691/32760`**, unconditionally. -/
theorem zeta_ext_neg11 : zeta_ext (-11) = 691 / 32760 :=
  zeta_neg11 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−11) = 691/32760` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg11 : TDLean.FE.zetaFE (-11) = ((691 / 32760 : ℝ) : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-11)
  rw [zeta_ext_neg11] at h
  push_cast at h ⊢
  exact h.symm

/-- `B'₁₁ = 0`. -/
theorem bernoulli'_eleven : bernoulli' 11 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten]

/-- `B'₁₂ = −691/2730`. -/
theorem bernoulli'_twelve : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    bernoulli'_eleven]

/-- `ζ(−11) = −B₁₂/12`, with mathlib's Bernoulli number `B₁₂ = −691/2730`. -/
theorem zeta_ext_neg11_bernoulli : zeta_ext (-11) = -((bernoulli 12 : ℚ) : ℝ) / 12 := by
  rw [zeta_ext_neg11, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_twelve]
  norm_num

end TDLean.Spectral.ZetaNeg11
