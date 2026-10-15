/-
  TDLean.Spectral.ZetaNeg17

  ORACLE: spectral-theory/ZetaNeg17.v

  WHAT THE ROCQ FILE PROVES. `ζ(−17) = −43867/14364` for the real extension
  `XiTwoSided.zeta_ext`. The two-sided functional equation at `s = 18`
  (`XiTwoSided.two_sided_reflection`) reads
  `π^{−9} Γ(9) ζ(18) = π^{17/2} GamH(−17/2) zeta_ext(−17)`; with `Γ(9) = 40320` (`Gam_9`),
  `ζ(18) = 43867π¹⁸/38979295480125` (`BaselZeta18Value.zeta_cont_18`),
  `GamH(−17/2) = −(512/34459425) Γ(1/2)` (`GamH_neg_17half`, via `GamN_neg17half`) and
  `Γ(1/2) = π^{1/2}`, the powers of `π` cancel (`zeta_neg17`, conditional on
  `Γ(1/2) = π^{1/2}`; `zeta_ext_neg17`, unconditional via `GammaHalf.Gam_half_Rpower`).
  `not_nonpos_int_neg17half` is the pole side condition. All 6 Rocq results are ported.

  TRANSCRIPTION. As in `ZetaNeg15`: Lean's `GamN`, `GamH`, `Gam` carry no positivity
  witnesses; the Rocq witnesses are kept as unused hypotheses. `Rpower PI y` is `π ^ y`.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `zetaFE_neg17`: `TDLean.FE.zetaFE (−17) = −43867/14364` for the repository's continued `ζ`.
  * `zeta_ext_neg17_bernoulli`: `ζ(−17) = −B₁₈/18`, with mathlib's `bernoulli 18 = 43867/798`
    (`bernoulli'_eighteen`, computed here from `ZetaNeg15.bernoulli'_sixteen`).
  * `Gam_9_Gamma`: `Real.Gamma 9 = 40320`; `GamH_neg_17half_Gamma`:
    `Γ(−17/2) = −(512/34459425)√π`.

  FINDINGS. All true as stated, none vacuous. `zeta_neg17` is conditional in Rocq on
  `Γ(1/2) = π^{1/2}`, a theorem (`GammaHalf.Gam_half_Rpower`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZetaNeg15
import TDLean.Spectral.BaselZeta18Value

namespace TDLean.Spectral.ZetaNeg17

open Real
open TDLean.Spectral.GammaReal (Gam Gam_eq_Gamma)
open TDLean.Spectral.GammaExtend (GamN)
open TDLean.Spectral.XiTwoSided (GamH GamH_eq_Gamma not_nonpos_int zeta_ext)

/-- ORACLE: spectral-theory/ZetaNeg17.v : Gam_9. `Γ(9) = 40320`. -/
theorem Gam_9 (_H : (0 : ℝ) < 9) : Gam 9 = 40320 := by
  rw [show (9 : ℝ) = 8 + 1 by norm_num, GammaRecur.Gam_recur 8 (by norm_num),
    ZetaNeg15.Gam_8 (by norm_num)]
  ring

/-- Beyond Rocq: `Γ(9) = 40320` for mathlib's `Real.Gamma`. -/
theorem Gam_9_Gamma : Real.Gamma 9 = 40320 := by
  rw [← Gam_eq_Gamma 9 (by norm_num), Gam_9 (by norm_num)]

/-- ORACLE: spectral-theory/ZetaNeg17.v : GamN_neg17half.
`GamN (−17/2) 9 = −(512/34459425) Γ(1/2)`. -/
theorem GamN_neg17half (_Hh : (0 : ℝ) < 1 / 2) (_H : 0 < -(17 / 2 : ℝ) + ((9 : ℕ) : ℝ)) :
    GamN (-(17 / 2)) 9 = -(512 / 34459425) * Gam (1 / 2) := by
  simp only [GamN, GammaExtend.prodshift]
  rw [show -(17 / 2 : ℝ) + ((9 : ℕ) : ℝ) = 1 / 2 by norm_num]
  push_cast
  field_simp
  ring

/-- ORACLE: spectral-theory/ZetaNeg17.v : GamH_neg_17half.
`GamH (−17/2) = −(512/34459425) Γ(1/2)`. -/
theorem GamH_neg_17half (Hh : (0 : ℝ) < 1 / 2) :
    GamH (-(17 / 2)) = -(512 / 34459425) * Gam (1 / 2) := by
  have H9 : 0 < -(17 / 2 : ℝ) + ((9 : ℕ) : ℝ) := by norm_num
  rw [ZetaNeg3.GamH_eq_GamN _ 9 H9, GamN_neg17half Hh H9]

/-- Beyond Rocq: `Γ(−17/2) = −(512/34459425)√π` (mathlib's `Γ`). -/
theorem GamH_neg_17half_Gamma : Real.Gamma (-(17 / 2)) = -(512 / 34459425) * √π := by
  rw [← GamH_eq_Gamma, GamH_neg_17half (by norm_num), GammaHalf.Gam_half]

/-- ORACLE: spectral-theory/ZetaNeg17.v : not_nonpos_int_neg17half.
`−17/2 ∉ {0, −1, −2, …}`. -/
theorem not_nonpos_int_neg17half : not_nonpos_int (-(17 / 2)) := by
  intro n h
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | m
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

/-- ORACLE: spectral-theory/ZetaNeg17.v : zeta_neg17.
Conditional in Rocq on `Γ(1/2) = π^{1/2}` (a theorem: `zeta_ext_neg17`). -/
theorem zeta_neg17 (Hh : (0 : ℝ) < 1 / 2) (HGh : Gam (1 / 2) = π ^ (1 / 2 : ℝ)) :
    zeta_ext (-17) = -(43867 / 14364) := by
  have HR := XiTwoSided.two_sided_reflection 18 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show (1 - (18 : ℝ)) / 2 = -(17 / 2) by norm_num]
                      exact not_nonpos_int_neg17half)
  rw [BaselZeta18Value.zeta_cont_18 (by norm_num) (by norm_num),
    show (18 : ℝ) / 2 = 9 by norm_num, Gam_9 (by norm_num),
    show (1 - (18 : ℝ)) / 2 = -(17 / 2) by norm_num, show (1 : ℝ) - 18 = -17 by norm_num,
    GamH_neg_17half Hh, HGh, neg_neg] at HR
  have hpi := pi_pos
  have h9 : π ^ (-(9 : ℝ)) = (π ^ 9)⁻¹ := by
    rw [rpow_neg hpi.le, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h172 : π ^ (17 / 2 : ℝ) * π ^ (1 / 2 : ℝ) = π ^ 9 := by
    rw [← rpow_add hpi, show (17 / 2 + 1 / 2 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [h9] at HR
  have HR' : 40320 * 43867 * π ^ 9 / 38979295480125
      = -(512 / 34459425) * π ^ 9 * zeta_ext (-17) := by
    have hp9 : π ^ 9 ≠ 0 := by positivity
    calc 40320 * 43867 * π ^ 9 / 38979295480125
          = (π ^ 9)⁻¹ * 40320 * (43867 * π ^ 18 / 38979295480125) := by
          field_simp
      _ = π ^ (17 / 2 : ℝ) * (-(512 / 34459425) * π ^ (1 / 2 : ℝ)) * zeta_ext (-17) := HR
      _ = -(512 / 34459425) * (π ^ (17 / 2 : ℝ) * π ^ (1 / 2 : ℝ)) * zeta_ext (-17) := by
          ring
      _ = _ := by rw [h172]
  have hp9 : 0 < π ^ 9 := by positivity
  have : π ^ 9 * (zeta_ext (-17) + 43867 / 14364) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hp9.ne'
  · linarith

/-- ORACLE: spectral-theory/ZetaNeg17.v : zeta_ext_neg17.
**`ζ(−17) = −43867/14364`**, unconditionally. -/
theorem zeta_ext_neg17 : zeta_ext (-17) = -(43867 / 14364) :=
  zeta_neg17 (by norm_num) GammaHalf.Gam_half_Rpower

/-! ## Beyond Rocq -/

/-- `ζ(−17) = −43867/14364` for the repository's continued `ζ` (`TDLean.FE.zetaFE`). -/
theorem zetaFE_neg17 : TDLean.FE.zetaFE (-17) = ((-(43867 / 14364) : ℝ) : ℂ) := by
  have h := XiTwoSided.zeta_ext_eq_zetaFE (-17)
  rw [zeta_ext_neg17] at h
  push_cast at h ⊢
  exact h.symm

/-- `B'₁₇ = 0`. -/
theorem bernoulli'_seventeen : bernoulli' 17 = 0 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    ZetaNeg11.bernoulli'_eleven, ZetaNeg11.bernoulli'_twelve, ZetaNeg13.bernoulli'_thirteen,
    ZetaNeg13.bernoulli'_fourteen, ZetaNeg15.bernoulli'_fifteen, ZetaNeg15.bernoulli'_sixteen]

/-- `B'₁₈ = 43867/798`. -/
theorem bernoulli'_eighteen : bernoulli' 18 = 43867 / 798 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    ZetaNeg5.bernoulli'_five, ZetaNeg5.bernoulli'_six, ZetaNeg7.bernoulli'_seven,
    ZetaNeg7.bernoulli'_eight, ZetaNeg9.bernoulli'_nine, ZetaNeg9.bernoulli'_ten,
    ZetaNeg11.bernoulli'_eleven, ZetaNeg11.bernoulli'_twelve, ZetaNeg13.bernoulli'_thirteen,
    ZetaNeg13.bernoulli'_fourteen, ZetaNeg15.bernoulli'_fifteen, ZetaNeg15.bernoulli'_sixteen,
    bernoulli'_seventeen]

/-- `ζ(−17) = −B₁₈/18`, with mathlib's Bernoulli number `B₁₈ = 43867/798`. -/
theorem zeta_ext_neg17_bernoulli : zeta_ext (-17) = -((bernoulli 18 : ℚ) : ℝ) / 18 := by
  rw [zeta_ext_neg17, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_eighteen]
  norm_num

end TDLean.Spectral.ZetaNeg17
