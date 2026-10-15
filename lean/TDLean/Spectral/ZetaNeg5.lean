/-
  TDLean.Spectral.ZetaNeg5

  ORACLE: spectral-theory/ZetaNeg5.v

  WHAT THE ROCQ FILE PROVES. `ζ(−5) = −1/252` for the real extension `XiTwoSided.zeta_ext`.
  The two-sided functional equation at `s = 6` (`XiTwoSided.two_sided_reflection`) reads
  `π^{−3} Γ(3) ζ(6) = π^{5/2} GamH(−5/2) zeta_ext(−5)`; with `Γ(3) = 2` (`Gam_3`),
  `ζ(6) = π⁶/945` (`BaselZeta6Value.zeta_cont_6`), `GamH(−5/2) = −(8/15) Γ(1/2)`
  (`GamH_neg_5half`, via `GamN_neg5half`) and `Γ(1/2) = π^{1/2}`, the powers of `π` cancel
  (`zeta_neg5`, conditional on `Γ(1/2) = π^{1/2}`; `zeta_ext_neg5`, unconditional via
  `GammaHalf.Gam_half_Rpower`). `not_nonpos_int_neg5half` is the pole side condition.
  All 6 Rocq results are ported with their names.

  TRANSCRIPTION. As in `ZetaNeg3`: Lean's `GamN`, `GamH`, `Gam` carry no positivity witnesses;
  the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg5`: `TDLean.FE.zetaFE (−5) = −1/252` for the repository's continuation of `ζ`.
  * `zeta_ext_neg5_bernoulli`: `ζ(−5) = −B₆/6`, with mathlib's `bernoulli 6 = 1/42`
    (`bernoulli'_six`, computed here; mathlib stops at `bernoulli'_four`).
  * `GamH_neg_5half_Gamma`: `Real.Gamma (−5/2) = −(8/15)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg5` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaNeg3
import TDLean.Spectral.BaselZeta6Value

namespace TDLean.Spectral.ZetaNeg5

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-- ORACLE: spectral-theory/ZetaNeg5.v : Gam_3. `Γ(3) = 2`. -/
theorem Gam_3 (_H : (0 : ℝ) < 3) : Gam 3 = 2 := by
  rw [show (3 : ℝ) = 2 + 1 by norm_num, GammaRecur.Gam_recur 2 two_pos,
    ZetaNeg3.Gam_2 two_pos]
  ring

/-- ORACLE: spectral-theory/ZetaNeg5.v : GamN_neg5half. `GamN (−5/2) 3 = −(8/15) Γ(1/2)`. -/
theorem GamN_neg5half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(5 / 2 : ℝ) + ((3 : ℕ) : ℝ)) :
    GamN (-(5 / 2)) 3 = -(8 / 15) * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(5 / 2 : ℝ) + ((3 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  ring

/-- ORACLE: spectral-theory/ZetaNeg5.v : GamH_neg_5half. `GamH (−5/2) = −(8/15) Γ(1/2)`. -/
theorem GamH_neg_5half (Hh : (0 : ℝ) < 1 / 2) : GamH (-(5 / 2)) = -(8 / 15) * Gam (1 / 2) := by
  have H3 : 0 < -(5 / 2 : ℝ) + ((3 : ℕ) : ℝ) := by norm_num
  rw [ZetaNeg3.GamH_eq_GamN _ 3 H3, GamN_neg5half Hh H3]

/-- Beyond Rocq: `Γ(−5/2) = −(8/15)√π` (mathlib's `Γ`). -/
theorem GamH_neg_5half_Gamma : Real.Gamma (-(5 / 2)) = -(8 / 15) * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_5half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg5.v : not_nonpos_int_neg5half. `−5/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg5half : not_nonpos_int (-(5 / 2)) := by
  intro n h
  rcases n with _ | _ | _ | m
  · norm_num at h
  · norm_num at h
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- ORACLE: spectral-theory/ZetaNeg5.v : zeta_neg5.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg5`). -/
theorem zeta_neg5 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-5) = -(1 / 252) := by
  have HR := XiTwoSided.two_sided_reflection 6 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (6 : ℝ)) / 2 = -(5 / 2) by norm_num]
                      exact not_nonpos_int_neg5half)
  rw [BaselZeta6Value.zeta_cont_6 (by norm_num) (by norm_num),
    show (6 : ℝ) / 2 = 3 by norm_num, Gam_3 (by norm_num),
    show (1 - (6 : ℝ)) / 2 = -(5 / 2) by norm_num, show (1 : ℝ) - 6 = -5 by norm_num,
    GamH_neg_5half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h3 : π ^ (-(3 : ℝ)) = (π ^ 3)⁻¹ := by
    rw [rpow_neg hpi.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h52 : π ^ (5 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 3 := by
    rw [← rpow_add hpi, show (5 / 2 + 1 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h3] at HR
  have HR' : 2 * π ^ 3 / 945 = -(8 / 15) * π ^ 3 * zeta_ext (-5) := by
    have hp3 : π ^ 3 ≠ 0 := by positivity
    calc 2 * π ^ 3 / 945 = (π ^ 3)⁻¹ * 2 * (π ^ 6 / 945) := by field_simp
      _ = π ^ (5 / 2 : ℝ) * (-(8 / 15) * π ^ (1 / 2 : ℝ)) * zeta_ext (-5) := HR
      _ = -(8 / 15) * (π ^ (5 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-5) := by ring
      _ = _ := by rw [h52]
  have hp3 : 0 < π ^ 3 := by positivity
  have : π ^ 3 * (zeta_ext (-5) + 1 / 252) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp3.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg5.v : zeta_ext_neg5. **`ζ(−5) = −1/252`**, unconditionally. -/
theorem zeta_ext_neg5 : zeta_ext (-5) = -(1 / 252) :=
  zeta_neg5 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−5) = −1/252` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg5 : TDLean.FE.zetaFE (-5) = (-(1 / 252) : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-5)
  rw [zeta_ext_neg5] at h
  push_cast at h
  exact h.symm

/-- `B'₅ = 0`. -/
theorem bernoulli'_five : bernoulli' 5 = 0 := by
  have h52 : Nat.choose 5 2 = 10 := by decide
  have h53 : Nat.choose 5 3 = 10 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h52, h53]

/-- `B'₆ = 1/42` (mathlib's examples stop at `bernoulli'_four`). -/
theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  have h62 : Nat.choose 6 2 = 15 := by decide
  have h63 : Nat.choose 6 3 = 20 := by decide
  have h64 : Nat.choose 6 4 = 15 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, h62, h63, h64, bernoulli'_five]

/-- `ζ(−5) = −B₆/6`, with mathlib's Bernoulli number `B₆ = 1/42`. -/
theorem zeta_ext_neg5_bernoulli : zeta_ext (-5) = -((bernoulli 6 : ℚ) : ℝ) / 6 := by
  rw [zeta_ext_neg5, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_six]
  norm_num

end TDLean.Spectral.ZetaNeg5
