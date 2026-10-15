/-
  TDLean.Spectral.CZeroFactorDisk

  ORACLE: spectral-theory/CZeroFactorDisk.v

  WHAT IS PROVED. Factoring one zero out of a disc-holomorphic function
  (`zero_factor_disk`): if `F` is pointwise continuous on `ℂ`, holomorphic on `|z| < R₂`
  (`1 < R₂`), `F w = 0` and `|w| < (R₂ − 1)/2`, then `F z = (z − w) H z` for all `z`, with `H`
  holomorphic on the whole disc `|z| < R₂` and pointwise continuous everywhere. The single
  Rocq result is ported.

  TRANSCRIPTION (`DICTIONARY.md`). `is_Cderiv F z d` is `HasDerivAt F d z`, `Cmod` the norm;
  the ε–δ continuity is kept literally (it is `Continuous`, `Metric.continuous_iff`).

  MATHLIB IDENTIFICATIONS. The cofactor is `dslope F w` (Rocq's `rphi F w dw`, equal to it by
  `CRemovableExt.rphi_eq_dslope`): `F z = (z − w) · dslope F w z` is `sub_smul_dslope`, and
  holomorphy at `w` is mathlib's removable-singularity theorem
  `Complex.differentiableOn_dslope`. Rocq's route (Goursat with one exceptional vertex, the
  primitive `PrimE`, `deriv_holo_radius`) is not needed.

  FINDINGS. True as stated, not vacuous. The location condition `|w| < (R₂ − 1)/2` and
  `1 < R₂` are artifacts of `deriv_holo_radius`: the honest statement (`zero_factor_open`)
  holds for any zero `w` in any open set `U` on which `F` is holomorphic, with the explicit
  cofactor `dslope F w`, and needs global continuity of `F` only for the continuity clause
  (`continuous_dslope_of_zero`). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CRemovableExtDom
import TDLean.Spectral.CPrimitiveDisk
import Mathlib.Analysis.Complex.RemovableSingularity

namespace TDLean.Spectral.CZeroFactorDisk

open Complex Set Filter Topology Metric

/-- The factorisation identity `F z = (z − w) · dslope F w z` at a zero `w`. -/
theorem eq_mul_dslope {F : ℂ → ℂ} {w : ℂ} (hFw : F w = 0) (z : ℂ) :
    F z = (z - w) * dslope F w z := by
  have := sub_smul_dslope F w z
  rw [smul_eq_mul, hFw, sub_zero] at this
  exact this.symm

/-- Honest form: at a zero `w` of `F` in an open set `U` where `F` is holomorphic, `F` factors
as `(z − w) · dslope F w z`, and the cofactor `dslope F w` is holomorphic on all of `U`. -/
theorem zero_factor_open {F : ℂ → ℂ} {U : Set ℂ} {w : ℂ} (hU : IsOpen U)
    (hF : DifferentiableOn ℂ F U) (hw : w ∈ U) (hFw : F w = 0) :
    (∀ z, F z = (z - w) * dslope F w z) ∧ DifferentiableOn ℂ (dslope F w) U :=
  ⟨eq_mul_dslope hFw, (Complex.differentiableOn_dslope (hU.mem_nhds hw)).2 hF⟩

/-- The cofactor `dslope F w` is continuous when `F` is continuous and differentiable at `w`. -/
theorem continuous_dslope_of_zero {F : ℂ → ℂ} {w : ℂ} (hc : Continuous F)
    (hd : DifferentiableAt ℂ F w) : Continuous (dslope F w) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = w
  · subst hz; exact continuousAt_dslope_same.2 hd
  · exact (continuousAt_dslope_of_ne hz).2 hc.continuousAt

/-- ORACLE: spectral-theory/CZeroFactorDisk.v : zero_factor_disk.
Factoring one zero out of a disc-holomorphic function, keeping the full disc. The cofactor is
`dslope F w`; see `zero_factor_open` for the version without the location condition. -/
theorem zero_factor_disk (F : ℂ → ℂ) (R2 : ℝ) (w : ℂ) (HR2 : 1 < R2)
    (Hw : ‖w‖ < (R2 - 1) / 2)
    (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFhol : ∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt F d z) (HFw : F w = 0) :
    ∃ H : ℂ → ℂ, (∀ z, F z = (z - w) * H z) ∧ (∀ z, ‖z‖ < R2 → ∃ d, HasDerivAt H d z) ∧
      (∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖H z' - H z‖ < eps) := by
  have hwR : w ∈ ball (0 : ℂ) R2 := by
    rw [mem_ball, dist_zero_right]
    have := norm_nonneg w
    linarith
  have hF : DifferentiableOn ℂ F (ball 0 R2) := fun z hz =>
    (HFhol z (by simpa using hz)).choose_spec.differentiableAt.differentiableWithinAt
  have hc : Continuous F := by
    rw [Metric.continuous_iff]
    intro z eps heps
    obtain ⟨del, hdel, h⟩ := HFptc z eps heps
    exact ⟨del, hdel, fun w hw => by
      simpa [dist_eq_norm] using h w (by simpa [dist_eq_norm] using hw)⟩
  obtain ⟨hfac, hH⟩ := zero_factor_open isOpen_ball hF hwR HFw
  have hHc := continuous_dslope_of_zero hc
    ((hF w hwR).differentiableAt (isOpen_ball.mem_nhds hwR))
  refine ⟨dslope F w, hfac, fun z hz => ?_, fun z eps heps => ?_⟩
  · have hzb : z ∈ ball (0 : ℂ) R2 := by simpa using hz
    exact ⟨_, ((hH z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt⟩
  · obtain ⟨del, hdel, h⟩ := Metric.continuous_iff.1 hHc z eps heps
    exact ⟨del, hdel, fun w hw => by
      simpa [dist_eq_norm] using h w (by simpa [dist_eq_norm] using hw)⟩

/-- Non-vacuity: `F z = z` on `|z| < 2` with the zero `w = 0` satisfies the hypotheses. -/
theorem zero_factor_disk_nonvacuous :
    ∃ H : ℂ → ℂ, (∀ z, z = (z - 0) * H z) ∧ (∀ z, ‖z‖ < 2 → ∃ d, HasDerivAt H d z) ∧
      (∀ z eps, 0 < eps → ∃ del, 0 < del ∧ ∀ z', ‖z' - z‖ < del → ‖H z' - H z‖ < eps) :=
  zero_factor_disk (fun z => z) 2 0 one_lt_two (by norm_num)
    (fun _ eps h => ⟨eps, h, fun _ hz => hz⟩) (fun z _ => ⟨1, hasDerivAt_id z⟩) rfl

end TDLean.Spectral.CZeroFactorDisk
