/-
  TDLean.Spectral.CGammaComplete

  ORACLE: spectral-theory/CGammaComplete.v

  WHAT THE ROCQ FILE PROVES. The complex functional equation of the repository's `GammaC`,
  `GammaC (z + 1) = z · GammaC z` for every `Re z > 0`, unconditionally:
  * `FE_diff_zero_halfplane`: `FE_diff = 0` on `{Re > 0}`, by `CWalk.reach` applied to
    `CFEChain.FE_diff_ptcont`, `GammaCFE.FE_diff_holo` and `GammaCFE.FE_diff_vanishes_real`;
  * `GammaC_FE_complete`: `GammaCFE.GammaC_FE`, via `GammaCFE.GammaC_FE_from_identity`;
  * `GammaC_functional_equation`: the same statement unfolded.
  All three are ported with the same statements and the Rocq proof route (through `reach`).

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `GammaC_functional_equation_Gamma`: the equation is mathlib's `Complex.Gamma_add_one`
    transported through `GammaC.GammaC_eq_Gamma` (`GammaC = Complex.Gamma` on `{Re > 0}`).
  * `GammaC_FE_iff_Gamma`: `GammaC_FE` is equivalent to mathlib's FE on `{Re > 0}`.

  FINDINGS. All true, none vacuous. Not new in the Lean port: `GammaCFE.FE_diff_eq_zero`,
  `GammaCFE.GammaC_FE_holds` and `GammaCFE.FE_diff_eq_zero_identity` already close the same
  gap (directly from mathlib, and by mathlib's identity theorem). This file is the third,
  Rocq-route proof of the same fact.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CFEChain
import TDLean.Spectral.CWalk

namespace TDLean.Spectral.CGammaComplete

open TDLean.Spectral.GammaC (GammaC GammaC_eq_Gamma)
open TDLean.Spectral.GammaCFE (FE_diff GammaC_FE GammaC_FE_from_identity)

/-- ORACLE: spectral-theory/CGammaComplete.v : FE_diff_zero_halfplane.
`FE_diff z = GammaC (z + 1) − z · GammaC z = 0` for every `Re z > 0` (via `CWalk.reach`). -/
theorem FE_diff_zero_halfplane (z : ℂ) (Hz : 0 < z.re) : FE_diff z = 0 := by
  refine CWalk.reach FE_diff CFEChain.FE_diff_ptcont GammaCFE.FE_diff_holo
    (fun s Hs => ?_) z Hz
  have : (⟨s, 0⟩ : ℂ) = (s : ℂ) := by apply Complex.ext <;> simp
  rw [this]
  exact GammaCFE.FE_diff_vanishes_real s Hs

/-- ORACLE: spectral-theory/CGammaComplete.v : GammaC_FE_complete.
The complex functional equation `GammaC_FE` holds on `Re z > 0`. -/
theorem GammaC_FE_complete : GammaC_FE :=
  GammaC_FE_from_identity FE_diff_zero_halfplane

/-- ORACLE: spectral-theory/CGammaComplete.v : GammaC_functional_equation.
**`GammaC (z + 1) = z · GammaC z` for every `Re z > 0`.** -/
theorem GammaC_functional_equation (z : ℂ) (Hz : 0 < z.re) :
    GammaC (z + 1) = z * GammaC z :=
  GammaC_FE_complete z Hz

/-! ## Beyond Rocq -/

/-- The Rocq-route functional equation, read through `GammaC = Complex.Gamma` on `{Re > 0}`,
is mathlib's `Complex.Gamma_add_one` there. -/
theorem GammaC_functional_equation_Gamma (z : ℂ) (Hz : 0 < z.re) :
    Complex.Gamma (z + 1) = z * Complex.Gamma z := by
  have Hz1 : 0 < (z + 1).re := by simp; linarith
  rw [← GammaC_eq_Gamma _ Hz1, ← GammaC_eq_Gamma _ Hz]
  exact GammaC_functional_equation z Hz

/-- The two proofs agree with mathlib: `GammaC_FE` is equivalent to mathlib's functional
equation on the right half-plane. -/
theorem GammaC_FE_iff_Gamma :
    GammaC_FE ↔ ∀ z : ℂ, 0 < z.re → Complex.Gamma (z + 1) = z * Complex.Gamma z := by
  constructor
  · intro _ z Hz; exact GammaC_functional_equation_Gamma z Hz
  · intro h z Hz
    have Hz1 : 0 < (z + 1).re := by simp; linarith
    rw [GammaC_eq_Gamma _ Hz1, GammaC_eq_Gamma _ Hz]
    exact h z Hz

end TDLean.Spectral.CGammaComplete
