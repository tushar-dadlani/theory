/-
  TDLean.Spectral.XiReflection

  ORACLE: spectral-theory/XiReflection.v

  WHAT THE ROCQ FILE PROVES. `0 < ∫₁² gtk a 1` (`int12_pos`) and hence `Γ(a) > 0` for `a > 0`
  (`Gam_pos`, `Gam = GammaReal.Gam`). With `Xi s := J s` (`RiemannThetaFE.J`), for real `s`:
  `Xi s = π^{−s/2} Γ(s/2) ζ(s)` for `s > 1` (`Xi_completed`, = `ZetaCompleted.zeta_completed_eq_J`,
  `ζ = Ell2ZetaCont.zeta_cont`); `Xi s = Xi (1 − s)` for `s ≠ 0, 1` (`Xi_symmetric`);
  `π^{−s/2} Γ(s/2) ζ(s) = Xi (1 − s)` for `s > 1` (`functional_equation`);
  `ζ(s) = J(s) π^{s/2} / Γ(s/2)` for `s > 1` (`zeta_solved`).
  All 6 Rocq results and the definition `Xi` are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `Xi_eq_completedZeta`: `Xi s = Λ(s)` (`TDLean.FE.completedZeta`) for every real `s`;
    `XiC_eq_Xi`: Riemann's `ξ` is `XiC s = s(s − 1)/2 · Xi s` (`s ≠ 0, 1`).
  * `Gam_pos_Gamma`: `Gam_pos` is `Real.Gamma_pos_of_pos` through `Gam = Γ`.
  * `Xi_completed_all`, `functional_equation_all`, `zeta_solved_all`: the three identities
    for every real `s > 0`, `s ≠ 1` (not only `s > 1`), via the repository's continuation
    `TDLean.FE.completedZeta_eq_zetaCont` and `Ell2ZetaCont.zeta_cont_eq_zetaCont`.

  FINDINGS.
  * Misnamed: `Xi` is the completed zeta `Λ(s) = π^{−s/2}Γ(s/2)ζ(s)`, not Riemann's `ξ`
    (`ξ = s(s−1)/2 · Λ`, which is `RiemannXiEntire.XiC`).
  * `Xi_symmetric` is algebra on the definition of `J` (no hypothesis needed,
    `RiemannThetaFE.J_symmetric_all`). `functional_equation` is the real-line functional
    equation only because `J = Λ` on all of ℝ (`RiemannThetaFE.J_eq_completedZeta`).
  * The header calls `zeta_solved` an "explicit continuation", but the Rocq statement is only
    for `s > 1`, where `ζ` is the Dirichlet series; `zeta_solved_all` is the continued
    statement on `(0, 1) ∪ (1, ∞)`.
  * `Gam_pos`: the Lean proof (Rocq's route, `∫₁² gtk > 0` and `gnear ≥ 0`) does not use
    `a > 0`, because Lean's `Gam` is total; for `a ≤ 0` that value is not `Γ(a)`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaReal
import TDLean.Spectral.ImproperCv1
import TDLean.Spectral.MellinElem
import TDLean.Spectral.RiemannThetaFE
import TDLean.Spectral.ZetaCompleted
import TDLean.Spectral.Ell2ZetaCont
import TDLean.Spectral.HagedornTransition
import TDLean.Spectral.RiemannXiEntire
import TDLean.FE.Transfer

namespace TDLean.Spectral.XiReflection

open Real
open TDLean.Spectral.GammaReal (Gam gtk Gam_eq_Gamma)
open TDLean.Spectral.RiemannThetaFE (J)
open TDLean.Spectral.Ell2ZetaCont (zeta_cont)

/-! ## Strict positivity of `Γ` -/

/-- ORACLE: spectral-theory/XiReflection.v : int12_pos. `0 < ∫₁² gtk a 1`. -/
theorem int12_pos (a : ℝ) : 0 < ∫ u in (1 : ℝ)..2, gtk a 1 u := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (GammaReal.gtk_int a 1 1 2)
    (fun u _ => ?_) (by norm_num)
  rw [gtk]
  exact mul_pos (Real.rpow_pos_of_pos (MellinElem.clamp_pos u) _) (Real.exp_pos _)

/-- ORACLE: spectral-theory/XiReflection.v : Gam_pos. `Γ(a) > 0` for `a > 0`. -/
theorem Gam_pos (a : ℝ) (_Ha : 0 < a) : 0 < Gam a := by
  -- Rocq's route: `Gam a = gnear + gtail ≥ 0 + ∫₁² gtk a 1 > 0`
  have ht : ∫ u in (1 : ℝ)..2, gtk a 1 u ≤ GammaReal.gtail a 1 :=
    CImproperIntegral.pint1_le_improper (gtk a 1) (GammaReal.gtk_int a 1)
      ((ImproperCv1.ImproperCv1_iff _ _).1 (GammaReal.gtail_spec a 1 one_pos))
      (fun x _ => GammaReal.gtk_nonneg a 1 x) 2 (by norm_num)
  have := GammaReal.gnear_pos a 1
  have := int12_pos a
  rw [Gam, GammaReal.mellin]; linarith

/-- `Gam_pos` through `Gam = Real.Gamma` is `Real.Gamma_pos_of_pos`. -/
theorem Gam_pos_Gamma (a : ℝ) (Ha : 0 < a) : 0 < Real.Gamma a := by
  rw [← Gam_eq_Gamma a Ha]; exact Gam_pos a Ha

/-! ## The completed zeta and the functional equation -/

/-- ORACLE (definition): spectral-theory/XiReflection.v : Xi. `Xi s = J s` (it is `Λ(s)`). -/
noncomputable def Xi (s : ℝ) : ℝ := J s

/-- `Xi` is the completed zeta `Λ = TDLean.FE.completedZeta` on the real line. -/
theorem Xi_eq_completedZeta (s : ℝ) : (Xi s : ℂ) = TDLean.FE.completedZeta s :=
  RiemannThetaFE.J_eq_completedZeta s

/-- Riemann's `ξ` (`XiC = TDLean.FE.xi`) is `s(s − 1)/2 · Xi s` (`s ≠ 0, 1`). -/
theorem XiC_eq_Xi (s : ℝ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    RiemannXiEntire.XiC (s : ℂ) = (s : ℂ) * ((s : ℂ) - 1) / 2 * (Xi s : ℂ) := by
  rw [Xi_eq_completedZeta, RiemannXiEntire.XiC_eq_completedZeta (by exact_mod_cast h0)
    (by exact_mod_cast h1)]

/-- ORACLE: spectral-theory/XiReflection.v : Xi_completed.
`Xi s = π^{−s/2} Γ(s/2) ζ(s)` for real `s > 1`. -/
theorem Xi_completed (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2) (Hs : 1 < s) :
    Xi s = π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s :=
  (ZetaCompleted.zeta_completed_eq_J s Hs0 Hs1 Hs2 Hs).symm

/-- ORACLE: spectral-theory/XiReflection.v : Xi_symmetric.
`Xi s = Xi (1 − s)` (`s ≠ 0, 1`; the hypotheses are unnecessary). -/
theorem Xi_symmetric (s : ℝ) (Hs0 : s ≠ 0) (Hs1 : s ≠ 1) : Xi s = Xi (1 - s) :=
  RiemannThetaFE.J_symmetric s Hs0 Hs1

/-- ORACLE: spectral-theory/XiReflection.v : functional_equation.
`π^{−s/2} Γ(s/2) ζ(s) = Xi (1 − s)` for real `s > 1`. -/
theorem functional_equation (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2)
    (Hs : 1 < s) : π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s = Xi (1 - s) := by
  rw [ZetaCompleted.zeta_completed_eq_J s Hs0 Hs1 Hs2 Hs]
  exact RiemannThetaFE.J_symmetric s Hs0.ne' Hs1

/-- ORACLE: spectral-theory/XiReflection.v : zeta_solved.
`ζ(s) = J(s) π^{s/2} / Γ(s/2)` for real `s > 1`. -/
theorem zeta_solved (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) (Hs2 : 0 < s / 2) (Hs : 1 < s) :
    zeta_cont s = J s * π ^ (s / 2) / Gam (s / 2) := by
  have HE := ZetaCompleted.zeta_completed_eq_J s Hs0 Hs1 Hs2 Hs
  have HG := Gam_pos (s / 2) Hs2
  rw [← HE, Real.rpow_neg Real.pi_pos.le]
  have : 0 < π ^ (s / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  field_simp

/-! ## Beyond Rocq: on all of `(0, 1) ∪ (1, ∞)` -/

/-- **Beyond Rocq.** `π^{−s/2} Γ(s/2) ζ(s) = J(s)` for every real `s > 0`, `s ≠ 1`
(`ζ = zeta_cont`, the continuation; `TDLean.FE.completedZeta_eq_zetaCont`). -/
theorem Xi_completed_all (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) :
    π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s = Xi s := by
  apply Complex.ofReal_injective
  rw [Xi_eq_completedZeta, TDLean.FE.completedZeta_eq_zetaCont (by simpa using Hs0)
    (by exact_mod_cast Hs1), Ell2ZetaCont.zeta_cont_eq_zetaCont s Hs1,
    Gam_eq_Gamma _ (by linarith)]
  push_cast
  rw [Complex.ofReal_cpow Real.pi_pos.le, ← Complex.Gamma_ofReal]
  push_cast
  ring_nf

/-- **Beyond Rocq.** `π^{−s/2} Γ(s/2) ζ(s) = Xi (1 − s)` for every real `s > 0`, `s ≠ 1`. -/
theorem functional_equation_all (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) :
    π ^ (-(s / 2)) * Gam (s / 2) * zeta_cont s = Xi (1 - s) := by
  rw [Xi_completed_all s Hs0 Hs1]; exact RiemannThetaFE.J_symmetric_all s

/-- **Beyond Rocq.** `ζ(s) = J(s) π^{s/2} / Γ(s/2)` for every real `s > 0`, `s ≠ 1`: the
continuation statement the Rocq header announces. -/
theorem zeta_solved_all (s : ℝ) (Hs0 : 0 < s) (Hs1 : s ≠ 1) :
    zeta_cont s = J s * π ^ (s / 2) / Gam (s / 2) := by
  have HE := Xi_completed_all s Hs0 Hs1
  have HG := Gam_pos (s / 2) (by linarith)
  rw [Xi] at HE
  rw [← HE, Real.rpow_neg Real.pi_pos.le]
  have : 0 < π ^ (s / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  field_simp

end TDLean.Spectral.XiReflection
