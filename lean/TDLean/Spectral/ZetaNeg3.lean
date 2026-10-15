/-
  TDLean.Spectral.ZetaNeg3

  ORACLE: spectral-theory/ZetaNeg3.v

  WHAT THE ROCQ FILE PROVES. `ζ(−3) = 1/120` for the real extension `XiTwoSided.zeta_ext`.
  The two-sided functional equation at `s = 4` (`XiTwoSided.two_sided_reflection`) reads
  `π^{−2} Γ(2) ζ(4) = π^{3/2} GamH(−3/2) zeta_ext(−3)`; with `Γ(2) = 1` (`Gam_2`),
  `ζ(4) = π⁴/90` (`BaselZeta4Value.zeta_cont_4`), `GamH(−3/2) = (4/3) Γ(1/2)`
  (`GamH_neg_3half`, via `GamN_neg3half` and the level-independence lemmas `GamN_up`,
  `GamN_indep`, `GamH_eq_GamN`) and `Γ(1/2) = π^{1/2}`, the powers of `π` cancel
  (`zeta_neg3`, conditional on `Γ(1/2) = π^{1/2}`; `zeta_ext_neg3`, unconditional via
  `GammaHalf.Gam_half_Rpower`). `not_nonpos_int_neg3half` is the pole side condition.
  All 10 Rocq results are ported with their names.

  TRANSCRIPTION. Lean's `GamN`, `GamH`, `Gam` carry no positivity witnesses (`GammaExtend`,
  `XiTwoSided`); the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg3`: `TDLean.FE.zetaFE (−3) = 1/120` for the repository's continuation of `ζ` to
    `ℂ \ {1}` (`XiTwoSided.zeta_ext_eq_zetaFE`).
  * `zeta_ext_neg3_bernoulli`: `ζ(−3) = −B₄/4` with mathlib's `bernoulli 4 = −1/30`.
  * `GamH_neg_3half_Gamma`: `Real.Gamma (−3/2) = (4/3)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg3` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`). `GamN_up`, `GamN_indep` are
  instances of `GamN = Real.Gamma` at every level above the pole (`GammaExtend.GamN_eq_Gamma`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.GammaRecur
import TDLean.Spectral.GammaOne
import TDLean.Spectral.GammaExtend
import TDLean.Spectral.XiReflection
import TDLean.Spectral.XiTwoSided
import TDLean.Spectral.GammaHalf
import TDLean.Spectral.BaselZeta4Value
import TDLean.Spectral.ZetaValues
import Mathlib.NumberTheory.Bernoulli

namespace TDLean.Spectral.ZetaNeg3

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN GamN_eq_Gamma)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-! ## Level-independence of `GamN` -/

/-- ORACLE: spectral-theory/ZetaNeg3.v : GamN_up. `GamN a N = GamN a (N + k)` above the pole. -/
theorem GamN_up (a : ℝ) (k N : ℕ) (HN : 0 < a + N) (HNk : 0 < a + ((N + k : ℕ) : ℝ)) :
    GamN a N = GamN a (N + k) := by
  rw [GamN_eq_Gamma a N HN, GamN_eq_Gamma a (N + k) HNk]

/-- ORACLE: spectral-theory/ZetaNeg3.v : GamN_indep. Any two valid levels agree. -/
theorem GamN_indep (a : ℝ) (N M : ℕ) (HN : 0 < a + N) (HM : 0 < a + M) :
    GamN a N = GamN a M := by
  rw [GamN_eq_Gamma a N HN, GamN_eq_Gamma a M HM]

/-- ORACLE: spectral-theory/ZetaNeg3.v : GamH_eq_GamN. `GamH a = GamN a N` at any valid level. -/
theorem GamH_eq_GamN (a : ℝ) (N : ℕ) (H : 0 < a + N) : GamH a = GamN a N := by
  rw [GamH_eq_Gamma, GamN_eq_Gamma a N H]

/-! ## `Γ(2) = 1` and `Γ(−3/2) = (4/3) Γ(1/2)` -/

/-- ORACLE: spectral-theory/ZetaNeg3.v : Gam_2. `Γ(2) = 1`. -/
theorem Gam_2 (_H : (0 : ℝ) < 2) : Gam 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, GammaRecur.Gam_recur 1 one_pos, GammaOne.Gam_1]
  ring

/-- ORACLE: spectral-theory/ZetaNeg3.v : GamN_neg3half. `GamN (−3/2) 2 = (4/3) Γ(1/2)`. -/
theorem GamN_neg3half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(3 / 2 : ℝ) + ((2 : ℕ) : ℝ)) :
    GamN (-(3 / 2)) 2 = 4 / 3 * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(3 / 2 : ℝ) + ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  ring

/-- ORACLE: spectral-theory/ZetaNeg3.v : GamH_neg_3half. `GamH (−3/2) = (4/3) Γ(1/2)`. -/
theorem GamH_neg_3half (Hh : (0 : ℝ) < 1 / 2) : GamH (-(3 / 2)) = 4 / 3 * Gam (1 / 2) := by
  have H2 : 0 < -(3 / 2 : ℝ) + ((2 : ℕ) : ℝ) := by norm_num
  rw [GamH_eq_GamN _ 2 H2, GamN_neg3half Hh H2]

/-- Beyond Rocq: `Γ(−3/2) = (4/3)√π` (mathlib's `Γ`). -/
theorem GamH_neg_3half_Gamma : Real.Gamma (-(3 / 2)) = 4 / 3 * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_3half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg3.v : not_nonpos_int_neg3half. `−3/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg3half : not_nonpos_int (-(3 / 2)) := by
  intro n h
  rcases n with _ | _ | m
  · norm_num at h
  · norm_num at h
  · push_cast at h; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-! ## `ζ(−3) = 1/120` -/

/-- ORACLE: spectral-theory/ZetaNeg3.v : zeta_neg3.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg3`). -/
theorem zeta_neg3 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-3) = 1 / 120 := by
  have HR := XiTwoSided.two_sided_reflection 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (4 : ℝ)) / 2 = -(3 / 2) by norm_num]
                      exact not_nonpos_int_neg3half)
  rw [BaselZeta4Value.zeta_cont_4 (by norm_num) (by norm_num),
    show (4 : ℝ) / 2 = 2 by norm_num, Gam_2 (by norm_num),
    show (1 - (4 : ℝ)) / 2 = -(3 / 2) by norm_num, show (1 : ℝ) - 4 = -3 by norm_num,
    GamH_neg_3half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h2 : π ^ (-(2 : ℝ)) = (π ^ 2)⁻¹ := by
    rw [rpow_neg hpi.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h32 : π ^ (3 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 2 := by
    rw [← rpow_add hpi, show (3 / 2 + 1 / 2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h2] at HR
  have HR' : π ^ 2 / 90 = 4 / 3 * π ^ 2 * zeta_ext (-3) := by
    have hp2 : π ^ 2 ≠ 0 := by positivity
    calc π ^ 2 / 90 = (π ^ 2)⁻¹ * 1 * (π ^ 4 / 90) := by field_simp
      _ = π ^ (3 / 2 : ℝ) * (4 / 3 * π ^ (1 / 2 : ℝ)) * zeta_ext (-3) := HR
      _ = 4 / 3 * (π ^ (3 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-3) := by ring
      _ = _ := by rw [h32]
  have hp2 : 0 < π ^ 2 := by positivity
  have : π ^ 2 * (zeta_ext (-3) - 1 / 120) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp2.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg3.v : zeta_ext_neg3. **`ζ(−3) = 1/120`**, unconditionally. -/
theorem zeta_ext_neg3 : zeta_ext (-3) = 1 / 120 :=
  zeta_neg3 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−3) = 1/120` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg3 : TDLean.FE.zetaFE (-3) = (1 / 120 : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-3)
  rw [zeta_ext_neg3] at h
  push_cast at h
  exact h.symm

/-- `ζ(−3) = −B₄/4`, with mathlib's Bernoulli number `B₄ = −1/30`. -/
theorem zeta_ext_neg3_bernoulli : zeta_ext (-3) = -((bernoulli 4 : ℚ) : ℝ) / 4 := by
  rw [zeta_ext_neg3, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]
  norm_num

end TDLean.Spectral.ZetaNeg3
