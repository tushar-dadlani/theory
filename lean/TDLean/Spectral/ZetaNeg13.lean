/-
  TDLean.Spectral.ZetaNeg13

  ORACLE: spectral-theory/ZetaNeg13.v

  WHAT THE ROCQ FILE PROVES. `ζ(−13) = −1/12` for the real extension `XiTwoSided.zeta_ext`.
  The two-sided functional equation at `s = 14` (`XiTwoSided.two_sided_reflection`) reads
  `π^{−7} Γ(7) ζ(14) = π^{13/2} GamH(−13/2) zeta_ext(−13)`; with `Γ(7) = 720` (`Gam_7`),
  `ζ(14) = 2π¹⁴/18243225` (`BaselZeta14Value.zeta_cont_14`),
  `GamH(−13/2) = −(128/135135) Γ(1/2)` (`GamH_neg_13half`, via `GamN_neg13half`) and
  `Γ(1/2) = π^{1/2}`, the powers of `π` cancel (`zeta_neg13`, conditional on
  `Γ(1/2) = π^{1/2}`; `zeta_ext_neg13`, unconditional via `GammaHalf.Gam_half_Rpower`).
  `not_nonpos_int_neg13half` is the pole side condition. All 6 Rocq results are ported.

  TRANSCRIPTION. As in `ZetaNeg11`: Lean's `GamN`, `GamH`, `Gam` carry no positivity
  witnesses; the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg13`: `TDLean.FE.zetaFE (−13) = −1/12` for the repository's continued `ζ`.
  * `zeta_ext_neg13_bernoulli`: `ζ(−13) = −B₁₄/14`, with mathlib's `bernoulli 14 = 7/6`
    (`bernoulli'_fourteen`, computed here from `ZetaNeg11.bernoulli'_twelve`).
  * `Gam_7_Gamma`: `Real.Gamma 7 = 720`; `GamH_neg_13half_Gamma`: `Γ(−13/2) = −(128/135135)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg13` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`). `ζ(−13) = ζ(−1) = −1/12`
  is a coincidence of values (`B₁₄/14 = B₂/2`), not an identity of the functions.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaNeg11
import TDLean.Spectral.BaselZeta14Value

namespace TDLean.Spectral.ZetaNeg13

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-- ORACLE: spectral-theory/ZetaNeg13.v : Gam_7. `Γ(7) = 720`. -/
theorem Gam_7 (_H : (0 : ℝ) < 7) : Gam 7 = 720 := by
  rw [show (7 : ℝ) = 6 + 1 by norm_num, GammaRecur.Gam_recur 6 (by norm_num),
    ZetaNeg11.Gam_6 (by norm_num)]
  ring

/-- Beyond Rocq: `Γ(7) = 720` for mathlib's `Real.Gamma`. -/
theorem Gam_7_Gamma : Real.Gamma 7 = 720 := by
  rw [← Gam_eq_Gamma 7 (by norm_num), Gam_7 (by norm_num)]

/-- ORACLE: spectral-theory/ZetaNeg13.v : GamN_neg13half.
`GamN (−13/2) 7 = −(128/135135) Γ(1/2)`. -/
theorem GamN_neg13half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(13 / 2 : ℝ) + ((7 : ℕ) : ℝ)) :
    GamN (-(13 / 2)) 7 = -(128 / 135135) * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(13 / 2 : ℝ) + ((7 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaNeg13.v : GamH_neg_13half.
`GamH (−13/2) = −(128/135135) Γ(1/2)`. -/
theorem GamH_neg_13half (Hh : (0 : ℝ) < 1 / 2) :
    GamH (-(13 / 2)) = -(128 / 135135) * Gam (1 / 2) := by
  have H7 : 0 < -(13 / 2 : ℝ) + ((7 : ℕ) : ℝ) := by norm_num
  rw [ZetaNeg3.GamH_eq_GamN _ 7 H7, GamN_neg13half Hh H7]

/-- Beyond Rocq: `Γ(−13/2) = −(128/135135)√π` (mathlib's `Γ`). -/
theorem GamH_neg_13half_Gamma : Real.Gamma (-(13 / 2)) = -(128 / 135135) * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_13half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg13.v : not_nonpos_int_neg13half.
`−13/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg13half : not_nonpos_int (-(13 / 2)) := by
  intro n h
  rcases n with _ | _ | _ | _ | _ | _ | _ | m
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- ORACLE: spectral-theory/ZetaNeg13.v : zeta_neg13.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg13`). -/
theorem zeta_neg13 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-13) = -(1 / 12) := by
  have HR := XiTwoSided.two_sided_reflection 14 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (14 : ℝ)) / 2 = -(13 / 2) by norm_num]
                      exact not_nonpos_int_neg13half)
  rw [BaselZeta14Value.zeta_cont_14 (by norm_num) (by norm_num),
    show (14 : ℝ) / 2 = 7 by norm_num, Gam_7 (by norm_num),
    show (1 - (14 : ℝ)) / 2 = -(13 / 2) by norm_num, show (1 : ℝ) - 14 = -13 by norm_num,
    GamH_neg_13half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h7 : π ^ (-(7 : ℝ)) = (π ^ 7)⁻¹ := by
    rw [rpow_neg hpi.le, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h132 : π ^ (13 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 7 := by
    rw [← rpow_add hpi, show (13 / 2 + 1 / 2 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h7] at HR
  have HR' : 720 * 2 * π ^ 7 / 18243225 = -(128 / 135135) * π ^ 7 * zeta_ext (-13) := by
    have hp7 : π ^ 7 ≠ 0 := by positivity
    calc 720 * 2 * π ^ 7 / 18243225 = (π ^ 7)⁻¹ * 720 * (2 * π ^ 14 / 18243225) := by
          field_simp
      _ = π ^ (13 / 2 : ℝ) * (-(128 / 135135) * π ^ (1 / 2 : ℝ)) * zeta_ext (-13) := HR
      _ = -(128 / 135135) * (π ^ (13 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-13) := by ring
      _ = _ := by rw [h132]
  have hp7 : 0 < π ^ 7 := by positivity
  have : π ^ 7 * (zeta_ext (-13) + 1 / 12) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp7.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg13.v : zeta_ext_neg13.
**`ζ(−13) = −1/12`**, unconditionally. -/
theorem zeta_ext_neg13 : zeta_ext (-13) = -(1 / 12) :=
  zeta_neg13 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−13) = −1/12` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg13 : TDLean.FE.zetaFE (-13) = ((-(1 / 12) : ℝ) : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-13)
  rw [zeta_ext_neg13] at h
  push_cast at h ⊢
  exact h.symm

/-- `B'₁₃ = 0`. -/
theorem bernoulli'_thirteen : bernoulli' 13 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    ZetaNeg11.bernoulli'_eleven, ZetaNeg11.bernoulli'_twelve]

/-- `B'₁₄ = 7/6`. -/
theorem bernoulli'_fourteen : bernoulli' 14 = 7 / 6 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    ZetaNeg11.bernoulli'_eleven, ZetaNeg11.bernoulli'_twelve, bernoulli'_thirteen]

/-- `ζ(−13) = −B₁₄/14`, with mathlib's Bernoulli number `B₁₄ = 7/6`. -/
theorem zeta_ext_neg13_bernoulli : zeta_ext (-13) = -((bernoulli 14 : ℚ) : ℝ) / 14 := by
  rw [zeta_ext_neg13, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_fourteen]
  norm_num

end TDLean.Spectral.ZetaNeg13
