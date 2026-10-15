/-
  TDLean.Spectral.CFEChain

  ORACLE: spectral-theory/CFEChain.v

  WHAT THE ROCQ FILE PROVES. One lemma, `FE_diff_ptcont`: `FE_diff z = GammaC (z+1) − z·GammaC z`
  (`GammaCFE.FE_diff`) is ε–δ continuous at every `z` with `Re z > 0`, from `FE_diff_holo` and
  `CHoloCalculus.is_Cderiv_cont`. The file is "brick 1" of a planned derivative chain feeding
  an identity-theorem argument that would discharge `GammaC_FE_from_identity`'s hypothesis.

  TRANSCRIPTION. `Cmod` is `‖·‖`, `Cminus` is `-`; `is_Cderiv` is `HasDerivAt`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `FE_diff_continuousOn`: `ContinuousOn FE_diff {z | 0 < Re z}` (the ε–δ statement is
    `Metric.continuousAt_iff`, `FE_diff_ptcont_iff`); `FE_diff_analyticOnNhd`: `FE_diff` is
    analytic on the right half-plane (mathlib's `DifferentiableOn.analyticOnNhd`).
  * `FE_diff_eqOn_zero`: `FE_diff = 0` on `Re z > 0` (`GammaCFE.FE_diff_eq_zero`, i.e.
    mathlib's `Complex.Gamma_add_one`).

  FINDINGS. True as stated, not vacuous, but the planned chain is moot: the target it is meant
  to feed (`FE_diff = 0` on `Re z > 0`, hence `GammaC_FE`) is already a theorem
  (`GammaCFE.FE_diff_eq_zero`, `GammaCFE.GammaC_FE_holds`), and the identity-theorem route is
  also done there (`GammaCFE.FE_diff_eq_zero_identity`). Given that, `FE_diff_ptcont` is the
  continuity of the zero function on the half-plane (`FE_diff_ptcont_of_zero`).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GammaCFE
import TDLean.Spectral.CHoloCalculus

namespace TDLean.Spectral.CFEChain

open Topology
open TDLean.Spectral.GammaCFE (FE_diff FE_diff_holo FE_diff_eq_zero)

/-- ORACLE: spectral-theory/CFEChain.v : FE_diff_ptcont.
`FE_diff` is ε–δ continuous at every `z` with `Re z > 0`. -/
theorem FE_diff_ptcont (z : ℂ) (Hz : 0 < z.re) (eps : ℝ) (Heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ z' : ℂ, ‖z' - z‖ < del → ‖FE_diff z' - FE_diff z‖ < eps := by
  obtain ⟨d, Hd⟩ := FE_diff_holo z Hz
  obtain ⟨del, Hdel, Hc⟩ := CHoloCalculus.is_Cderiv_cont Hd eps Heps
  refine ⟨del, Hdel, fun z' Hz' => ?_⟩
  have := Hc (z' - z) Hz'
  rwa [add_sub_cancel] at this

/-- The ε–δ form of `FE_diff_ptcont` is mathlib's `ContinuousAt`. -/
theorem FE_diff_ptcont_iff (z : ℂ) :
    (∀ eps : ℝ, 0 < eps → ∃ del, 0 < del ∧
      ∀ z' : ℂ, ‖z' - z‖ < del → ‖FE_diff z' - FE_diff z‖ < eps) ↔ ContinuousAt FE_diff z := by
  rw [Metric.continuousAt_iff]
  simp only [dist_eq_norm, gt_iff_lt]

/-- `FE_diff` is continuous on the right half-plane. -/
theorem FE_diff_continuousOn : ContinuousOn FE_diff {z : ℂ | 0 < z.re} := fun z hz =>
  ((FE_diff_ptcont_iff z).1 (FE_diff_ptcont z hz)).continuousWithinAt

/-- `FE_diff` is analytic on the right half-plane. -/
theorem FE_diff_analyticOnNhd : AnalyticOnNhd ℂ FE_diff {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
  obtain ⟨d, hd⟩ := FE_diff_holo z hz
  exact hd.differentiableAt.differentiableWithinAt

/-- **`FE_diff` is identically `0` on `Re z > 0`** (the goal of the planned chain). -/
theorem FE_diff_eqOn_zero : Set.EqOn FE_diff 0 {z : ℂ | 0 < z.re} := fun z hz =>
  FE_diff_eq_zero z hz

/-- `FE_diff_ptcont` re-derived from `FE_diff = 0` (any `del` works, here `del = 1`). -/
theorem FE_diff_ptcont_of_zero (z : ℂ) (Hz : 0 < z.re) (eps : ℝ) (Heps : 0 < eps) :
    ∃ del, 0 < del ∧ ∀ z' : ℂ, ‖z' - z‖ < del → 0 < z'.re →
      ‖FE_diff z' - FE_diff z‖ < eps :=
  ⟨1, one_pos, fun z' _ hz' => by rw [FE_diff_eq_zero z' hz', FE_diff_eq_zero z Hz]; simpa⟩

end TDLean.Spectral.CFEChain
