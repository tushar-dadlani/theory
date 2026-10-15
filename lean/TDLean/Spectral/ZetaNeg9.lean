/-
  TDLean.Spectral.ZetaNeg9

  ORACLE: spectral-theory/ZetaNeg9.v

  WHAT THE ROCQ FILE PROVES. `ζ(−9) = −1/132` for the real extension `XiTwoSided.zeta_ext`.
  The two-sided functional equation at `s = 10` (`XiTwoSided.two_sided_reflection`) reads
  `π^{−5} Γ(5) ζ(10) = π^{9/2} GamH(−9/2) zeta_ext(−9)`; with `Γ(5) = 24` (`Gam_5`),
  `ζ(10) = π¹⁰/93555` (`BaselZeta10Value.zeta_cont_10`), `GamH(−9/2) = −(32/945) Γ(1/2)`
  (`GamH_neg_9half`, via `GamN_neg9half`) and `Γ(1/2) = π^{1/2}`, the powers of `π` cancel
  (`zeta_neg9`, conditional on `Γ(1/2) = π^{1/2}`; `zeta_ext_neg9`, unconditional via
  `GammaHalf.Gam_half_Rpower`). `not_nonpos_int_neg9half` is the pole side condition.
  All 6 Rocq results are ported with their names.

  TRANSCRIPTION. As in `ZetaNeg7`: Lean's `GamN`, `GamH`, `Gam` carry no positivity witnesses;
  the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg9`: `TDLean.FE.zetaFE (−9) = −1/132` for the repository's continuation of `ζ`.
  * `zeta_ext_neg9_bernoulli`: `ζ(−9) = −B₁₀/10`, with mathlib's `bernoulli 10 = 5/66`
    (`bernoulli'_ten`, computed here from `ZetaNeg7.bernoulli'_eight`).
  * `Gam_5_Gamma`: `Real.Gamma 5 = 24`; `GamH_neg_9half_Gamma`: `Γ(−9/2) = −(32/945)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg9` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaNeg7
import TDLean.Spectral.BaselZeta10Value

namespace TDLean.Spectral.ZetaNeg9

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-- ORACLE: spectral-theory/ZetaNeg9.v : Gam_5. `Γ(5) = 24`. -/
theorem Gam_5 (_H : (0 : ℝ) < 5) : Gam 5 = 24 := by
  rw [show (5 : ℝ) = 4 + 1 by norm_num, GammaRecur.Gam_recur 4 (by norm_num),
    ZetaNeg7.Gam_4 (by norm_num)]
  ring

/-- Beyond Rocq: `Γ(5) = 24` for mathlib's `Real.Gamma`. -/
theorem Gam_5_Gamma : Real.Gamma 5 = 24 := by
  rw [← Gam_eq_Gamma 5 (by norm_num), Gam_5 (by norm_num)]

/-- ORACLE: spectral-theory/ZetaNeg9.v : GamN_neg9half. `GamN (−9/2) 5 = −(32/945) Γ(1/2)`. -/
theorem GamN_neg9half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(9 / 2 : ℝ) + ((5 : ℕ) : ℝ)) :
    GamN (-(9 / 2)) 5 = -(32 / 945) * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(9 / 2 : ℝ) + ((5 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaNeg9.v : GamH_neg_9half. `GamH (−9/2) = −(32/945) Γ(1/2)`. -/
theorem GamH_neg_9half (Hh : (0 : ℝ) < 1 / 2) :
    GamH (-(9 / 2)) = -(32 / 945) * Gam (1 / 2) := by
  have H5 : 0 < -(9 / 2 : ℝ) + ((5 : ℕ) : ℝ) := by norm_num
  rw [ZetaNeg3.GamH_eq_GamN _ 5 H5, GamN_neg9half Hh H5]

/-- Beyond Rocq: `Γ(−9/2) = −(32/945)√π` (mathlib's `Γ`). -/
theorem GamH_neg_9half_Gamma : Real.Gamma (-(9 / 2)) = -(32 / 945) * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_9half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg9.v : not_nonpos_int_neg9half. `−9/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg9half : not_nonpos_int (-(9 / 2)) := by
  intro n h
  rcases n with _ | _ | _ | _ | _ | m
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- ORACLE: spectral-theory/ZetaNeg9.v : zeta_neg9.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg9`). -/
theorem zeta_neg9 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-9) = -(1 / 132) := by
  have HR := XiTwoSided.two_sided_reflection 10 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (10 : ℝ)) / 2 = -(9 / 2) by norm_num]
                      exact not_nonpos_int_neg9half)
  rw [BaselZeta10Value.zeta_cont_10 (by norm_num) (by norm_num),
    show (10 : ℝ) / 2 = 5 by norm_num, Gam_5 (by norm_num),
    show (1 - (10 : ℝ)) / 2 = -(9 / 2) by norm_num, show (1 : ℝ) - 10 = -9 by norm_num,
    GamH_neg_9half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h5 : π ^ (-(5 : ℝ)) = (π ^ 5)⁻¹ := by
    rw [rpow_neg hpi.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h92 : π ^ (9 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 5 := by
    rw [← rpow_add hpi, show (9 / 2 + 1 / 2 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h5] at HR
  have HR' : 24 * π ^ 5 / 93555 = -(32 / 945) * π ^ 5 * zeta_ext (-9) := by
    have hp5 : π ^ 5 ≠ 0 := by positivity
    calc 24 * π ^ 5 / 93555 = (π ^ 5)⁻¹ * 24 * (π ^ 10 / 93555) := by field_simp
      _ = π ^ (9 / 2 : ℝ) * (-(32 / 945) * π ^ (1 / 2 : ℝ)) * zeta_ext (-9) := HR
      _ = -(32 / 945) * (π ^ (9 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-9) := by ring
      _ = _ := by rw [h92]
  have hp5 : 0 < π ^ 5 := by positivity
  have : π ^ 5 * (zeta_ext (-9) + 1 / 132) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp5.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg9.v : zeta_ext_neg9. **`ζ(−9) = −1/132`**, unconditionally. -/
theorem zeta_ext_neg9 : zeta_ext (-9) = -(1 / 132) :=
  zeta_neg9 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−9) = −1/132` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg9 : TDLean.FE.zetaFE (-9) = (-(1 / 132) : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-9)
  rw [zeta_ext_neg9] at h
  push_cast at h
  exact h.symm

/-- `B'₉ = 0`. -/
theorem bernoulli'_nine : bernoulli' 9 = 0 := by
  have h2 : Nat.choose 9 2 = 36 := by decide
  have h3 : Nat.choose 9 3 = 84 := by decide
  have h4 : Nat.choose 9 4 = 126 := by decide
  have h5 : Nat.choose 9 5 = 126 := by decide
  have h6 : Nat.choose 9 6 = 84 := by decide
  have h7 : Nat.choose 9 7 = 36 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h2, h3, h4, h5, h6, h7,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight]

/-- `B'₁₀ = 5/66`. -/
theorem bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  have h2 : Nat.choose 10 2 = 45 := by decide
  have h3 : Nat.choose 10 3 = 120 := by decide
  have h4 : Nat.choose 10 4 = 210 := by decide
  have h5 : Nat.choose 10 5 = 252 := by decide
  have h6 : Nat.choose 10 6 = 210 := by decide
  have h7 : Nat.choose 10 7 = 120 := by decide
  have h8 : Nat.choose 10 8 = 45 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h2, h3, h4, h5, h6, h7, h8,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, bernoulli'_nine]

/-- `ζ(−9) = −B₁₀/10`, with mathlib's Bernoulli number `B₁₀ = 5/66`. -/
theorem zeta_ext_neg9_bernoulli : zeta_ext (-9) = -((bernoulli 10 : ℚ) : ℝ) / 10 := by
  rw [zeta_ext_neg9, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_ten]
  norm_num

end TDLean.Spectral.ZetaNeg9
