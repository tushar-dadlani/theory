/-
  TDLean.Spectral.CCoeffTwo

  ORACLE: spectral-theory/CCoeffTwo.v

  What the Rocq file proves. Borel–Carathéodory step 3 (the step itself; the inequality is
  not in the file): the second derivative at the centre as a circle integral. For `G` entire
  with derivative `Gp`, ε-δ continuous, `0 < R`, and `A2 = ∫₀^{2π} G(arc R t) · wgt R t dt`
  (`wgt R t = (arc R t)⁻²`), `Gp' (0) = A2/π` (`second_deriv_circle`). Route through the
  Cauchy-power tower `fseq G R`: `G' = fseq 1` and `Gp = fseq 1` on `|z| < R/2`
  (`G_deriv_fs1`, `Gp_eq_fs1`), so `Gp' (0) = fseq 2 (0)` (`Gpp_fs2`); the clamp is the identity
  at `0` (`clamp0`), `Ψ₃(0) = i · A2` (`Psi3_A2`, by `CArcWeight.kernel3_wgt`), and
  `2 · (2πi)⁻¹ · i = 1/π` (`coeff2_const`) gives `fseq 2 (0) = A2/π` (`fs2_const`). Helpers
  `HGc`, `HGgb`, `HGhol`.

  Transcription. `is_Cderiv` is `HasDerivAt`, `mkC 0 (2π)` is `⟨0, 2π⟩`, `RtoC r` is `(r : ℂ)`,
  `Ci` is `I`; `Cintf` is `CIntegral2.Cintf` (no witness argument; `= ∫` for the continuous
  integrand, `A2_eq_integral`). Section hypotheses are explicit arguments; the Prop-valued
  `Definition`s `HGc`, `HGgb` are theorems.

  mathlib identifications (beyond Rocq). `G''(0) = iteratedDeriv 2 G 0 = A2/π`
  (`iteratedDeriv_two_eq_A2`), and `∮_{|z|=R} G z / z³ dz = i · A2`
  (`circleIntegral_eq_I_mul_A2`, from `CArcWeight.circleIntegral_mul_inv_cube`), i.e. the
  Cauchy formula `G''(0)/2! = (2πi)⁻¹ ∮ G/z³`.

  Findings. True as stated, not vacuous (checked in Rocq on `z², z³, exp`, …). The hypotheses
  `HGptc` (continuity) and `Hker` (continuity of the integrand) are redundant: both follow from
  `G` entire (`second_deriv_circle'` assumes only `0 < R` and `G' = Gp` everywhere).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CAnalyticTowerF
import TDLean.Spectral.CCircleBound
import TDLean.Spectral.CDerivUnique
import TDLean.Spectral.CIntfLinear
import TDLean.Spectral.CArcWeight

namespace TDLean.Spectral.CCoeffTwo

open Complex Metric TDLean.Spectral.CSegInt TDLean.Spectral.CPathIntegral
open TDLean.Spectral.CIntegral2 TDLean.Spectral.CCauchyAnalytic TDLean.Spectral.CAnalyticTower
open TDLean.Spectral.CArcWeight (wgt kernel3_wgt Ccont_G_wgt)

/-- ORACLE: spectral-theory/CCoeffTwo.v : coeff2_const. `2 · (2πi)⁻¹ · (i X) = X/π`. -/
theorem coeff2_const (X : ℂ) :
    ((2 : ℝ) : ℂ) * ((⟨0, 2 * Real.pi⟩ : ℂ)⁻¹ * (I * X)) = ((Real.pi⁻¹ : ℝ) : ℂ) * X := by
  have h : (⟨0, 2 * Real.pi⟩ : ℂ) = 2 * Real.pi * I := by apply Complex.ext <;> simp
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [h]; push_cast; field_simp

/-- ORACLE: spectral-theory/CCoeffTwo.v : HGc. -/
theorem HGc (G : ℂ → ℂ)
    (HGptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps) :
    CcontC G :=
  PerronRemovable.ptcont_CcontC G HGptc

/-- ORACLE: spectral-theory/CCoeffTwo.v : HGgb. -/
theorem HGgb (G : ℂ → ℂ) (Rr : ℝ)
    (HGptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps) :
    ∃ Mg, 0 ≤ Mg ∧ ∀ u, ‖G (arc Rr u)‖ ≤ Mg := by
  simpa only [arc_eq_circleMap] using CCircleBound.Ccont_circle_bounded G Rr (HGc G HGptc)

/-- ORACLE: spectral-theory/CCoeffTwo.v : HGhol. -/
theorem HGhol (G Gp : ℂ → ℂ) (Rr : ℝ) (HG : ∀ z, HasDerivAt G (Gp z) z) :
    ∀ z, ‖z‖ < Rr + 1 → ∃ d, HasDerivAt G d z :=
  fun z _ => ⟨Gp z, HG z⟩

/-- ORACLE: spectral-theory/CCoeffTwo.v : A2. The weighted circle integral
`∫₀^{2π} G(arc R t) · (arc R t)⁻² dt`. -/
noncomputable def A2 (G : ℂ → ℂ) (Rr : ℝ) : ℂ :=
  Cintf (fun t => G (arc Rr t) * wgt Rr t) 0 (2 * Real.pi)

theorem A2_eq_integral (G : ℂ → ℂ) (Rr : ℝ)
    (Hker : Ccont fun t => G (arc Rr t) * wgt Rr t) :
    A2 G Rr = ∫ t in (0 : ℝ)..2 * Real.pi, G (arc Rr t) * wgt Rr t :=
  Cintf_eq Hker _ _

section CoeffTwo

variable {G Gp : ℂ → ℂ} {Rr : ℝ}

/-- ORACLE: spectral-theory/CCoeffTwo.v : G_deriv_fs1. -/
theorem G_deriv_fs1 (HR : 0 < Rr)
    (HGptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps)
    (HG : ∀ z, HasDerivAt G (Gp z) z) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    HasDerivAt G (fseq G Rr 1 z) z := by
  refine PerronRemovable.is_Cderiv_congr G (fseq G Rr 0) z _ (Rr / 2 - ‖z‖) (by linarith)
    (fun w hw => ?_) (fseq_chain HR (HGc G HGptc) (HGgb G Rr HGptc) 0 z Hz)
  refine (CAnalyticTowerF.fseq0_eq G Rr HR (HGc G HGptc) HGptc (HGhol G Gp Rr HG) w ?_).symm
  have := norm_le_insert' w z; linarith

/-- ORACLE: spectral-theory/CCoeffTwo.v : Gp_eq_fs1. -/
theorem Gp_eq_fs1 (HR : 0 < Rr)
    (HGptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps)
    (HG : ∀ z, HasDerivAt G (Gp z) z) (z : ℂ) (Hz : ‖z‖ < Rr / 2) :
    Gp z = fseq G Rr 1 z :=
  CDerivUnique.is_Cderiv_unique (HG z) (G_deriv_fs1 HR HGptc HG z Hz)

/-- ORACLE: spectral-theory/CCoeffTwo.v : Gpp_fs2. -/
theorem Gpp_fs2 (HR : 0 < Rr)
    (HGptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps)
    (HG : ∀ z, HasDerivAt G (Gp z) z) :
    HasDerivAt Gp (fseq G Rr 2 0) 0 :=
  PerronRemovable.is_Cderiv_congr Gp (fseq G Rr 1) 0 _ (Rr / 2) (by linarith)
    (fun w hw => Gp_eq_fs1 HR HGptc HG w (by simpa using hw))
    (fseq_chain HR (HGc G HGptc) (HGgb G Rr HGptc) 1 0 (by simp; linarith))

/-- ORACLE: spectral-theory/CCoeffTwo.v : clamp0. -/
theorem clamp0 (HR : 0 < Rr) : clampw Rr 0 0 = 0 :=
  clampw_id 0 (by simp; linarith)

/-- ORACLE: spectral-theory/CCoeffTwo.v : Psi3_A2. `Ψ₃(0) = i · A2`. -/
theorem Psi3_A2 (HR : 0 < Rr) (Hker : Ccont fun t => G (arc Rr t) * wgt Rr t) :
    Psi G Rr 3 0 = I * A2 G Rr := by
  rw [Psi, PhiN, clamp0 HR, A2_eq_integral G Rr Hker]
  exact (intervalIntegral.integral_congr fun t _ => kernel3_wgt G Rr t HR).trans
    (intervalIntegral.integral_const_mul _ _)

/-- ORACLE: spectral-theory/CCoeffTwo.v : fs2_const. `fseq 2 (0) = A2/π`. -/
theorem fs2_const (HR : 0 < Rr) (Hker : Ccont fun t => G (arc Rr t) * wgt Rr t) :
    fseq G Rr 2 0 = ((Real.pi⁻¹ : ℝ) : ℂ) * A2 G Rr := by
  rw [fseq, Psi3_A2 HR Hker, cc, ← coeff2_const]
  norm_num

/-- ORACLE: spectral-theory/CCoeffTwo.v : second_deriv_circle.
`G''(0) = A2/π`, `A2 = ∫₀^{2π} G(arc R t) (arc R t)⁻² dt`. -/
theorem second_deriv_circle (HR : 0 < Rr)
    (HGptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖G z' - G z‖ < eps)
    (HG : ∀ z, HasDerivAt G (Gp z) z) (Hker : Ccont fun t => G (arc Rr t) * wgt Rr t) :
    HasDerivAt Gp (((Real.pi⁻¹ : ℝ) : ℂ) * A2 G Rr) 0 := by
  rw [← fs2_const HR Hker]; exact Gpp_fs2 HR HGptc HG

/-! ## Beyond Rocq: redundant hypotheses dropped, mathlib forms -/

/-- `second_deriv_circle` with only `0 < R` and `G' = Gp` everywhere. -/
theorem second_deriv_circle' (HR : 0 < Rr) (HG : ∀ z, HasDerivAt G (Gp z) z) :
    HasDerivAt Gp (((Real.pi⁻¹ : ℝ) : ℂ) * A2 G Rr) 0 := by
  have hc : Continuous G := continuous_iff_continuousAt.2 fun z => (HG z).continuousAt
  refine second_deriv_circle HR (fun z eps heps => ?_) HG
    (Ccont_G_wgt G Rr HR (CcontC_of_continuous hc))
  obtain ⟨del, hdel, h⟩ := Metric.continuous_iff.1 hc z eps heps
  exact ⟨del, hdel, fun w hw => by simpa [dist_eq_norm] using h w (by simpa [dist_eq_norm])⟩

/-- For `G` entire: `G''(0) = A2/π`. -/
theorem iteratedDeriv_two_eq_A2 (HR : 0 < Rr) (hG : Differentiable ℂ G) :
    iteratedDeriv 2 G 0 = ((Real.pi⁻¹ : ℝ) : ℂ) * A2 G Rr := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (second_deriv_circle' (Gp := deriv G) HR fun z => (hG z).hasDerivAt).deriv

/-- For `G` entire: `∮_{|z|=R} G z / z³ dz = i · A2`. -/
theorem circleIntegral_eq_I_mul_A2 (HR : 0 < Rr) (hG : Continuous G) :
    (∮ z in C(0, Rr), G z * (z ^ 3)⁻¹) = I * A2 G Rr := by
  rw [A2_eq_integral G Rr (Ccont_G_wgt G Rr HR (CcontC_of_continuous hG))]
  exact CArcWeight.circleIntegral_mul_inv_cube G Rr HR

end CoeffTwo

end TDLean.Spectral.CCoeffTwo
