/-
  TDLean.Spectral.ZetaNeg7

  ORACLE: spectral-theory/ZetaNeg7.v

  WHAT THE ROCQ FILE PROVES. `ζ(−7) = 1/240` for the real extension `XiTwoSided.zeta_ext`.
  The two-sided functional equation at `s = 8` (`XiTwoSided.two_sided_reflection`) reads
  `π^{−4} Γ(4) ζ(8) = π^{7/2} GamH(−7/2) zeta_ext(−7)`; with `Γ(4) = 6` (`Gam_4`),
  `ζ(8) = π⁸/9450` (`BaselZeta8Value.zeta_cont_8`), `GamH(−7/2) = (16/105) Γ(1/2)`
  (`GamH_neg_7half`, via `GamN_neg7half`) and `Γ(1/2) = π^{1/2}`, the powers of `π` cancel
  (`zeta_neg7`, conditional on `Γ(1/2) = π^{1/2}`; `zeta_ext_neg7`, unconditional via
  `GammaHalf.Gam_half_Rpower`). `not_nonpos_int_neg7half` is the pole side condition.
  All 6 Rocq results are ported with their names.

  TRANSCRIPTION. As in `ZetaNeg5`: Lean's `GamN`, `GamH`, `Gam` carry no positivity witnesses;
  the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg7`: `TDLean.FE.zetaFE (−7) = 1/240` for the repository's continuation of `ζ`.
  * `zeta_ext_neg7_bernoulli`: `ζ(−7) = −B₈/8`, with mathlib's `bernoulli 8 = −1/30`
    (`bernoulli'_eight`, computed here from `ZetaNeg5.bernoulli'_six`).
  * `GamH_neg_7half_Gamma`: `Real.Gamma (−7/2) = (16/105)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg7` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaNeg5
import TDLean.Spectral.BaselZeta8Value

namespace TDLean.Spectral.ZetaNeg7

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-- ORACLE: spectral-theory/ZetaNeg7.v : Gam_4. `Γ(4) = 6`. -/
theorem Gam_4 (_H : (0 : ℝ) < 4) : Gam 4 = 6 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num, GammaRecur.Gam_recur 3 (by norm_num),
    ZetaNeg5.Gam_3 (by norm_num)]
  ring

/-- ORACLE: spectral-theory/ZetaNeg7.v : GamN_neg7half. `GamN (−7/2) 4 = (16/105) Γ(1/2)`. -/
theorem GamN_neg7half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(7 / 2 : ℝ) + ((4 : ℕ) : ℝ)) :
    GamN (-(7 / 2)) 4 = 16 / 105 * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(7 / 2 : ℝ) + ((4 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaNeg7.v : GamH_neg_7half. `GamH (−7/2) = (16/105) Γ(1/2)`. -/
theorem GamH_neg_7half (Hh : (0 : ℝ) < 1 / 2) : GamH (-(7 / 2)) = 16 / 105 * Gam (1 / 2) := by
  have H4 : 0 < -(7 / 2 : ℝ) + ((4 : ℕ) : ℝ) := by norm_num
  rw [ZetaNeg3.GamH_eq_GamN _ 4 H4, GamN_neg7half Hh H4]

/-- Beyond Rocq: `Γ(−7/2) = (16/105)√π` (mathlib's `Γ`). -/
theorem GamH_neg_7half_Gamma : Real.Gamma (-(7 / 2)) = 16 / 105 * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_7half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg7.v : not_nonpos_int_neg7half. `−7/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg7half : not_nonpos_int (-(7 / 2)) := by
  intro n h
  rcases n with _ | _ | _ | _ | m
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- ORACLE: spectral-theory/ZetaNeg7.v : zeta_neg7.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg7`). -/
theorem zeta_neg7 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-7) = 1 / 240 := by
  have HR := XiTwoSided.two_sided_reflection 8 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (8 : ℝ)) / 2 = -(7 / 2) by norm_num]
                      exact not_nonpos_int_neg7half)
  rw [BaselZeta8Value.zeta_cont_8 (by norm_num) (by norm_num),
    show (8 : ℝ) / 2 = 4 by norm_num, Gam_4 (by norm_num),
    show (1 - (8 : ℝ)) / 2 = -(7 / 2) by norm_num, show (1 : ℝ) - 8 = -7 by norm_num,
    GamH_neg_7half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h4 : π ^ (-(4 : ℝ)) = (π ^ 4)⁻¹ := by
    rw [rpow_neg hpi.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h72 : π ^ (7 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 4 := by
    rw [← rpow_add hpi, show (7 / 2 + 1 / 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h4] at HR
  have HR' : 6 * π ^ 4 / 9450 = 16 / 105 * π ^ 4 * zeta_ext (-7) := by
    have hp4 : π ^ 4 ≠ 0 := by positivity
    calc 6 * π ^ 4 / 9450 = (π ^ 4)⁻¹ * 6 * (π ^ 8 / 9450) := by field_simp
      _ = π ^ (7 / 2 : ℝ) * (16 / 105 * π ^ (1 / 2 : ℝ)) * zeta_ext (-7) := HR
      _ = 16 / 105 * (π ^ (7 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-7) := by ring
      _ = _ := by rw [h72]
  have hp4 : 0 < π ^ 4 := by positivity
  have : π ^ 4 * (zeta_ext (-7) - 1 / 240) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp4.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg7.v : zeta_ext_neg7. **`ζ(−7) = 1/240`**, unconditionally. -/
theorem zeta_ext_neg7 : zeta_ext (-7) = 1 / 240 :=
  zeta_neg7 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−7) = 1/240` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg7 : TDLean.FE.zetaFE (-7) = (1 / 240 : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-7)
  rw [zeta_ext_neg7] at h
  push_cast at h
  exact h.symm

/-- `B'₇ = 0`. -/
theorem bernoulli'_seven : bernoulli' 7 = 0 := by
  have h72 : Nat.choose 7 2 = 21 := by decide
  have h73 : Nat.choose 7 3 = 35 := by decide
  have h74 : Nat.choose 7 4 = 35 := by decide
  have h75 : Nat.choose 7 5 = 21 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h72, h73, h74, h75,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six]

/-- `B'₈ = −1/30`. -/
theorem bernoulli'_eight : bernoulli' 8 = -(1 / 30) := by
  have h82 : Nat.choose 8 2 = 28 := by decide
  have h83 : Nat.choose 8 3 = 56 := by decide
  have h84 : Nat.choose 8 4 = 70 := by decide
  have h85 : Nat.choose 8 5 = 56 := by decide
  have h86 : Nat.choose 8 6 = 28 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h82, h83, h84, h85, h86,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, bernoulli'_seven]

/-- `ζ(−7) = −B₈/8`, with mathlib's Bernoulli number `B₈ = −1/30`. -/
theorem zeta_ext_neg7_bernoulli : zeta_ext (-7) = -((bernoulli 8 : ℚ) : ℝ) / 8 := by
  rw [zeta_ext_neg7, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_eight]
  norm_num

end TDLean.Spectral.ZetaNeg7
