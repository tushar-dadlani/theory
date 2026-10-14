/-
  TDLean.Spectral.FourierPartialSum

  ORACLE: spectral-theory/FourierPartialSum.v

  WHAT IS PROVED. Both Rocq results: linearity of the Rocq Riemann integral on `[−π, π]`,
  * `RI_scal`: `∫ c·g = c·∫ g` and `RI_add`: `∫ (u + v) = ∫ u + ∫ v`,
  for continuous integrands and every choice of integrability witnesses.

  TRANSCRIPTION. `Riemann_integrable f a b`, `RiemannInt pr` are `RiemannInt.Riemann_integrable`,
  `RiemannInt.RiemannInt`; `RiemannInt pr = ∫ x in a..b, f x` for every witness
  (`RiemannInt.RiemannInt_eq`). `continuity g` is `Continuous g`.

  MATHLIB IDENTIFICATIONS AND BEYOND ROCQ. Through `RiemannInt_eq` both are mathlib's
  `intervalIntegral.integral_const_mul` and `intervalIntegral.integral_add`.
  `RI_scal_general`, `RI_add_general`: the continuity hypotheses are unnecessary (the witnesses
  already give integrability) and any interval `[a, b]` works. `RI_scal_witness`,
  `RI_add_witness`: for continuous integrands the witnesses exist, so the Rocq statements are
  not vacuous.

  FINDINGS. True as stated; not vacuous. The Rocq header's "F2 kernel representation" and
  "single-mode identity" are announced as next steps and are not in this file. The continuity
  hypotheses are redundant. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DirichletIntegral

namespace TDLean.Spectral.FourierPartialSum

open Real TDLean.Spectral.RiemannInt
open TDLean.Spectral.RiemannSumGeneral (riemann_integrable_of_continuousOn)

/-- Linearity in the scalar, for every interval and witnesses (no continuity needed). -/
theorem RI_scal_general (g : ℝ → ℝ) (c a b : ℝ) (pr1 : Riemann_integrable g a b)
    (pr2 : Riemann_integrable (fun x => c * g x) a b) :
    RiemannInt pr2 = c * RiemannInt pr1 := by
  rw [RiemannInt_eq, RiemannInt_eq, intervalIntegral.integral_const_mul]

/-- Additivity, for every interval and witnesses (no continuity needed). -/
theorem RI_add_general (u v : ℝ → ℝ) (a b : ℝ) (pr1 : Riemann_integrable u a b)
    (pr2 : Riemann_integrable v a b) (pr3 : Riemann_integrable (fun x => u x + v x) a b) :
    RiemannInt pr3 = RiemannInt pr1 + RiemannInt pr2 := by
  rw [RiemannInt_eq, RiemannInt_eq, RiemannInt_eq,
    intervalIntegral.integral_add pr1.intervalIntegrable pr2.intervalIntegrable]

/-- ORACLE: spectral-theory/FourierPartialSum.v : RI_scal.
`∫_{−π}^{π} c·g = c·∫_{−π}^{π} g` for continuous `g`, any witnesses. -/
theorem RI_scal (g : ℝ → ℝ) (c : ℝ) (_hg : Continuous g)
    (pr1 : Riemann_integrable g (-π) π) (pr2 : Riemann_integrable (fun x => c * g x) (-π) π) :
    RiemannInt pr2 = c * RiemannInt pr1 :=
  RI_scal_general g c _ _ pr1 pr2

/-- ORACLE: spectral-theory/FourierPartialSum.v : RI_add.
`∫_{−π}^{π} (u + v) = ∫ u + ∫ v` for continuous `u, v`, any witnesses. -/
theorem RI_add (u v : ℝ → ℝ) (_hu : Continuous u) (_hv : Continuous v)
    (pr1 : Riemann_integrable u (-π) π) (pr2 : Riemann_integrable v (-π) π)
    (pr3 : Riemann_integrable (fun x => u x + v x) (-π) π) :
    RiemannInt pr3 = RiemannInt pr1 + RiemannInt pr2 :=
  RI_add_general u v _ _ pr1 pr2 pr3

theorem neg_pi_le_pi : -π ≤ π := by linarith [pi_pos]

/-- Non-vacuity of `RI_scal`: for continuous `g` the witnesses exist and the identity holds. -/
theorem RI_scal_witness (g : ℝ → ℝ) (c : ℝ) (hg : Continuous g) :
    ∃ (pr1 : Riemann_integrable g (-π) π) (pr2 : Riemann_integrable (fun x => c * g x) (-π) π),
      RiemannInt pr2 = c * RiemannInt pr1 :=
  ⟨riemann_integrable_of_continuousOn neg_pi_le_pi hg.continuousOn,
    riemann_integrable_of_continuousOn neg_pi_le_pi (continuous_const.mul hg).continuousOn,
    RI_scal g c hg _ _⟩

/-- Non-vacuity of `RI_add`: for continuous `u, v` the witnesses exist and the identity
holds. -/
theorem RI_add_witness (u v : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) :
    ∃ (pr1 : Riemann_integrable u (-π) π) (pr2 : Riemann_integrable v (-π) π)
      (pr3 : Riemann_integrable (fun x => u x + v x) (-π) π),
      RiemannInt pr3 = RiemannInt pr1 + RiemannInt pr2 :=
  ⟨riemann_integrable_of_continuousOn neg_pi_le_pi hu.continuousOn,
    riemann_integrable_of_continuousOn neg_pi_le_pi hv.continuousOn,
    riemann_integrable_of_continuousOn neg_pi_le_pi (hu.add hv).continuousOn,
    RI_add u v hu hv _ _ _⟩

end TDLean.Spectral.FourierPartialSum
