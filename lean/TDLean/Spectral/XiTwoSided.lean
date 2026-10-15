/-
  TDLean.Spectral.XiTwoSided

  ORACLE: spectral-theory/XiTwoSided.v

  WHAT THE ROCQ FILE PROVES. A total extended Gamma `GamH a := GamN a (lvl a)`
  (`GammaExtend.GamN` at a level `lvl a` with `a + lvl a > 0`); `GamH a = Γ(a)` for `a > 0`
  (`GamH_eq_pos`); with `not_nonpos_int a := ∀ n, a ≠ −n`, `prodshift a N ≠ 0`
  (`prodshift_ne0`) and `GamH a ≠ 0` (`GamH_ne0`). With `zeta_ext x := J x π^{x/2}/GamH(x/2)`
  (`J = RiemannThetaFE.J`) and `Xic x := π^{−x/2} GamH(x/2) zeta_ext x`: `Xic x = J x` off the
  poles (`Xic_eq_J`), `zeta_ext = ζ` on `(1, ∞)` (`zeta_ext_agree`, `ζ = Ell2ZetaCont.zeta_cont`),
  `Xic s = Xic (1 − s)` (`Xic_symmetric`), and the two-sided real functional equation
  `π^{−s/2} Γ(s/2) ζ(s) = π^{−(1−s)/2} GamH((1−s)/2) zeta_ext(1 − s)` for real `s > 1` with
  `(1 − s)/2` not a non-positive integer (`two_sided_reflection`).
  All 8 Rocq results and the 5 definitions are ported with their names.

  TRANSCRIPTION. Rocq's `lvl a` is `S n` for an `n > −a` from `nat_gt`; Lean takes
  `⌈−a⌉₊ + 1`. Any level works (`GammaExtend.GamN_coherent`), and `GamH` does not depend on it
  (`GamH_eq_Gamma`). `Rpower PI y` is `π ^ y` (`π > 0`).

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `GamH_eq_Gamma`: `GamH = Real.Gamma` on all of `ℝ` (poles included, both `0`).
  * `zeta_ext_eq_zetaFE`: `zeta_ext x = TDLean.FE.zetaFE x` for every real `x`, the repository's
    continuation of `ζ` to `ℂ \ {1}` (`ζ = Λ π^{s/2}/Γ(s/2)`); so the right side of
    `two_sided_reflection` really is `π^{−(1−s)/2} Γ((1−s)/2) ζ(1 − s)` with the continued `ζ`
    (`two_sided_reflection_zetaFE`).
  * `Xic_eq_completedZeta`: off the poles, `Xic` is `Λ = TDLean.FE.completedZeta`.

  FINDINGS.
  * Misnamed: `Xic` ("the completed ξ") is `Λ = π^{−s/2}Γ(s/2)ζ(s)`, not Riemann's
    `ξ = s(s−1)/2 · Λ` (as already for `XiReflection.Xi`).
  * `Xic_symmetric`: the hypotheses `s ≠ 0, 1` are unused (`J` is symmetric everywhere).
  * `two_sided_reflection`: the hypothesis `not_nonpos_int ((1 − s)/2)` is necessary. At odd
    `s = 3` the left side is `Λ(3) ≠ 0` and the right side is `0`, because `GamH(−1) = 0` is
    the division convention at a pole (`two_sided_reflection_fails_at_three`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.GammaExtend
import TDLean.Spectral.MellinTail
import TDLean.Spectral.RiemannThetaFE
import TDLean.Spectral.ZetaCompleted
import TDLean.Spectral.XiReflection
import TDLean.Spectral.Ell2ZetaCont
import TDLean.FE.Strip

namespace TDLean.Spectral.XiTwoSided

open Real
open TDLean.Spectral.GammaReal (Gam)
open TDLean.Spectral.GammaExtend (GamN prodshift GamN_pos GamN_eq_Gamma)
open TDLean.Spectral.RiemannThetaFE (J)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-! ## A total `Γ` -/

/-- ORACLE (definition): spectral-theory/XiTwoSided.v : lvl. A level `N` with `0 < a + N`
(Lean: `⌈−a⌉₊ + 1`). -/
noncomputable def lvl (a : ℝ) : ℕ := ⌈-a⌉₊ + 1

/-- ORACLE: spectral-theory/XiTwoSided.v : lvl_pos. -/
theorem lvl_pos (a : ℝ) : 0 < a + lvl a := by
  have := Nat.le_ceil (-a)
  simp only [lvl, Nat.cast_add, Nat.cast_one]
  linarith

/-- ORACLE (definition): spectral-theory/XiTwoSided.v : GamH. `GamN a (lvl a)`. -/
noncomputable def GamH (a : ℝ) : ℝ := GamN a (lvl a)

/-- ORACLE: spectral-theory/XiTwoSided.v : GamH_eq_pos. -/
theorem GamH_eq_pos (a : ℝ) (Ha : 0 < a) : GamH a = Gam a := GamN_pos _ a Ha

/-- **`GamH` is mathlib's `Γ`** on all of `ℝ` (at the poles both are `0`). -/
theorem GamH_eq_Gamma (a : ℝ) : GamH a = Real.Gamma a := GamN_eq_Gamma a _ (lvl_pos a)

/-- ORACLE (definition): spectral-theory/XiTwoSided.v : not_nonpos_int. -/
def not_nonpos_int (a : ℝ) : Prop := ∀ n : ℕ, a ≠ -n

/-- ORACLE: spectral-theory/XiTwoSided.v : prodshift_ne0. -/
theorem prodshift_ne0 (a : ℝ) (N : ℕ) (Hnn : not_nonpos_int a) : prodshift a N ≠ 0 := by
  induction N with
  | zero => simp [prodshift]
  | succ N ih =>
    simp only [prodshift]
    refine mul_ne_zero (fun h => Hnn N (by linarith)) ih

/-- ORACLE: spectral-theory/XiTwoSided.v : GamH_ne0. -/
theorem GamH_ne0 (a : ℝ) (Hnn : not_nonpos_int a) : GamH a ≠ 0 := by
  rw [GamH_eq_Gamma]; exact Real.Gamma_ne_zero Hnn

/-! ## The continued zeta and the completed function -/

/-- ORACLE (definition): spectral-theory/XiTwoSided.v : zeta_ext.
`J(x) π^{x/2} / GamH(x/2)`. -/
noncomputable def zeta_ext (x : ℝ) : ℝ := J x * π ^ (x / 2) / GamH (x / 2)

/-- ORACLE (definition): spectral-theory/XiTwoSided.v : Xic.
`π^{−x/2} GamH(x/2) zeta_ext x` (this is `Λ`, not Riemann's `ξ`). -/
noncomputable def Xic (x : ℝ) : ℝ := π ^ (-(x / 2)) * GamH (x / 2) * zeta_ext x

/-- ORACLE: spectral-theory/XiTwoSided.v : Xic_eq_J. -/
theorem Xic_eq_J (x : ℝ) (Hnn : not_nonpos_int (x / 2)) : Xic x = J x := by
  have hG := GamH_ne0 _ Hnn
  have hp : π ^ (x / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  rw [Xic, zeta_ext, rpow_neg pi_pos.le]
  field_simp

/-- ORACLE: spectral-theory/XiTwoSided.v : zeta_ext_agree. -/
theorem zeta_ext_agree (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2) (Hs : 1 < s) :
    zeta_ext s = zeta_cont s := by
  rw [XiReflection.zeta_solved s Hs0 Hs1 Hs2 Hs, zeta_ext, GamH_eq_pos _ Hs2]

/-- ORACLE: spectral-theory/XiTwoSided.v : Xic_symmetric.
(`s ≠ 0, 1` unused: `J` is symmetric everywhere.) -/
theorem Xic_symmetric (s : ℝ) (Hns : not_nonpos_int (s / 2))
    (Hnr : not_nonpos_int ((1 - s) / 2)) (_Hs0 : s ≠ 0) (_Hs1 : s ≠ 1) :
    Xic s = Xic (1 - s) := by
  rw [Xic_eq_J s Hns, Xic_eq_J _ Hnr]; exact RiemannThetaFE.J_symmetric_all s

/-- ORACLE: spectral-theory/XiTwoSided.v : two_sided_reflection.
`π^{−s/2} Γ(s/2) ζ(s) = π^{−(1−s)/2} GamH((1−s)/2) zeta_ext(1 − s)`, real `s > 1`. -/
theorem two_sided_reflection (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2)
    (Hs : 1 < s) (Hnr : not_nonpos_int ((1 - s) / 2)) :
    π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s
      = π ^ (-((1 - s) / 2)) * GamH ((1 - s) / 2) * zeta_ext (1 - s) := by
  rw [ZetaCompleted.zeta_completed_eq_J s Hs0 Hs1 Hs2 Hs, RiemannThetaFE.J_symmetric_all s]
  exact (Xic_eq_J (1 - s) Hnr).symm

/-! ## Beyond Rocq: identifications -/

/-- **`zeta_ext` is the repository's continued `ζ`** (`TDLean.FE.zetaFE`, `Λ π^{s/2}/Γ(s/2)`)
on all of `ℝ`. -/
theorem zeta_ext_eq_zetaFE (x : ℝ) : (zeta_ext x : ℂ) = TDLean.FE.zetaFE x := by
  rw [zeta_ext, GamH_eq_Gamma, TDLean.FE.zetaFE, ← RiemannThetaFE.J_eq_completedZeta]
  push_cast
  rw [Complex.ofReal_cpow pi_pos.le, ← Complex.Gamma_ofReal]
  push_cast
  rfl

/-- Off the poles, `Xic` is the completed zeta `Λ = TDLean.FE.completedZeta`. -/
theorem Xic_eq_completedZeta (x : ℝ) (Hnn : not_nonpos_int (x / 2)) :
    (Xic x : ℂ) = TDLean.FE.completedZeta x := by
  rw [Xic_eq_J x Hnn, RiemannThetaFE.J_eq_completedZeta]

/-- `two_sided_reflection` with mathlib's `Γ` and the continued `ζ` on the right:
`π^{−s/2} Γ(s/2) ζ(s) = π^{−(1−s)/2} Γ((1−s)/2) ζ(1 − s)` for real `s > 1`, `s` not odd. -/
theorem two_sided_reflection_zetaFE (s : ℝ) (Hs : 1 < s)
    (Hnr : not_nonpos_int ((1 - s) / 2)) :
    ((π ^ (-(s / 2)) * Real.Gamma (s / 2) * zeta_cont s : ℝ) : ℂ)
      = ((π ^ (-((1 - s) / 2)) * Real.Gamma ((1 - s) / 2) : ℝ) : ℂ)
        * TDLean.FE.zetaFE ((1 - s : ℝ) : ℂ) := by
  rw [← zeta_ext_eq_zetaFE, ← GamH_eq_Gamma ((1 - s) / 2),
    ← GammaReal.Gam_eq_Gamma _ (by linarith),
    two_sided_reflection s (by linarith) (by linarith) (by linarith) Hs Hnr]
  push_cast; ring

/-- **The pole hypothesis of `two_sided_reflection` is necessary.** At `s = 3`
(`(1 − s)/2 = −1`) the left side is `Λ(3) ≠ 0` while the right side is `0`. -/
theorem two_sided_reflection_fails_at_three :
    π ^ (-((3 : ℝ) / 2)) * Gam ((3 : ℝ) / 2) * zeta_cont 3
      ≠ π ^ (-((1 - (3 : ℝ)) / 2)) * GamH ((1 - (3 : ℝ)) / 2) * zeta_ext (1 - 3) := by
  have hR : GamH ((1 - (3 : ℝ)) / 2) = 0 := by
    rw [GamH_eq_Gamma, show (1 - (3 : ℝ)) / 2 = -((1 : ℕ) : ℝ) by norm_num,
      Real.Gamma_neg_nat_eq_zero]
  rw [hR, mul_zero, zero_mul]
  intro h
  have hL := ZetaCompleted.zeta_completed_eq_completedZeta 3 (by norm_num)
  rw [h] at hL
  have hne := TDLean.FE.completedZeta_ne_zero_of_one_lt_re (s := (3 : ℂ)) (by norm_num)
  rw [show ((3 : ℝ) : ℂ) = 3 by norm_num, Complex.ofReal_zero] at hL
  exact hne hL.symm

end TDLean.Spectral.XiTwoSided
