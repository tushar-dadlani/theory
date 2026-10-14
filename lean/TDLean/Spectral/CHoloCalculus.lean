/-
  TDLean.Spectral.CHoloCalculus

  ORACLE: spectral-theory/CHoloCalculus.v

  What the Rocq file proves. The reciprocal rule `d/dw (1/G w) = -(G z)⁻² G'(z)` for
  `G z ≠ 0` (`Cderiv_invc`), the quotient rule (`Cderiv_div`), "complex-differentiable ⇒
  continuous" in ε-δ form (`is_Cderiv_cont`), and non-vanishing on a disc around a point
  where a differentiable function is nonzero (`Cderiv_nonzero_nbhd`).

  mathlib identification. `HasDerivAt.inv`, `HasDerivAt.mul`, `HasDerivAt.continuousAt`
  with `Metric.continuousAt_iff`, all through `Holomorphic.is_Cderiv_iff_hasDerivAt`.

  Findings. `is_Cderiv_cont` and `Cderiv_nonzero_nbhd` only use continuity at `z`;
  `Cderiv_nonzero_nbhd_of_continuousAt` records the stronger form (`ContinuousAt` suffices).
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CDeriv

namespace TDLean.Spectral.CHoloCalculus

open TDLean.Spectral.CDeriv

/-- ORACLE: spectral-theory/CHoloCalculus.v : Cderiv_invc. -/
theorem Cderiv_invc {G : ℂ → ℂ} {z dG : ℂ} (hG : HasDerivAt G dG z) (hz : G z ≠ 0) :
    HasDerivAt (fun w => (G w)⁻¹) (-(G z * G z)⁻¹ * dG) z :=
  Cderiv_comp (Cderiv_inv hz) hG

/-- ORACLE: spectral-theory/CHoloCalculus.v : Cderiv_div. -/
theorem Cderiv_div {F G : ℂ → ℂ} {z dF dG : ℂ} (hF : HasDerivAt F dF z)
    (hG : HasDerivAt G dG z) (hz : G z ≠ 0) :
    HasDerivAt (fun w => F w * (G w)⁻¹)
      (dF * (G z)⁻¹ + F z * (-(G z * G z)⁻¹ * dG)) z :=
  Cderiv_mul hF (Cderiv_invc hG hz)

/-- Continuity at `z`, in the Coq ε-δ shape (`‖h‖ < δ → ‖F (z+h) - F z‖ < ε`). -/
theorem continuousAt_iff_eps {F : ℂ → ℂ} {z : ℂ} :
    ContinuousAt F z ↔ ∀ ε > 0, ∃ δ > 0, ∀ h : ℂ, ‖h‖ < δ → ‖F (z + h) - F z‖ < ε := by
  rw [Metric.continuousAt_iff]
  refine forall₂_congr fun ε _ => exists_congr fun δ => and_congr_right fun _ => ?_
  constructor
  · intro H h hh; simpa [dist_eq_norm] using H (x := z + h) (by simpa [dist_eq_norm] using hh)
  · intro H y hy
    simpa [dist_eq_norm] using H (y - z) (by simpa [dist_eq_norm] using hy)

/-- ORACLE: spectral-theory/CHoloCalculus.v : is_Cderiv_cont. -/
theorem is_Cderiv_cont {F : ℂ → ℂ} {z d : ℂ} (hF : HasDerivAt F d z) :
    ∀ eps > 0, ∃ del > 0, ∀ h : ℂ, ‖h‖ < del → ‖F (z + h) - F z‖ < eps :=
  continuousAt_iff_eps.1 hF.continuousAt

/-- Stronger form: continuity at `z` suffices for local non-vanishing. -/
theorem Cderiv_nonzero_nbhd_of_continuousAt {F : ℂ → ℂ} {z : ℂ} (hF : ContinuousAt F z)
    (hz : F z ≠ 0) : ∃ del > 0, ∀ h : ℂ, ‖h‖ < del → F (z + h) ≠ 0 := by
  obtain ⟨del, hdel, H⟩ := continuousAt_iff_eps.1 hF ‖F z‖ (norm_pos_iff.2 hz)
  refine ⟨del, hdel, fun h hh h0 => ?_⟩
  have := H h hh
  rw [h0, zero_sub, norm_neg] at this
  exact lt_irrefl _ this

/-- ORACLE: spectral-theory/CHoloCalculus.v : Cderiv_nonzero_nbhd. -/
theorem Cderiv_nonzero_nbhd {F : ℂ → ℂ} {z d : ℂ} (hF : HasDerivAt F d z) (hz : F z ≠ 0) :
    ∃ del > 0, ∀ h : ℂ, ‖h‖ < del → F (z + h) ≠ 0 :=
  Cderiv_nonzero_nbhd_of_continuousAt hF.continuousAt hz

end TDLean.Spectral.CHoloCalculus
