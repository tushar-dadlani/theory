/-
  TDLean.Spectral.CDerivGlobal

  ORACLE: spectral-theory/CDerivGlobal.v

  What the Rocq file proves. For `F` entire (ε-δ continuous everywhere, `HFptc`, and
  differentiable everywhere, `HFhol`), the function `Fderiv z = fseq F (radz z) 1 z` — level 1
  of the Cauchy-power tower (`CAnalyticTower.fseq`) at the point-dependent radius
  `radz z = 4(‖z‖ + 1)` (`radz`, `radz_pos`) — is a derivative of `F` at every point
  (`Fderiv_spec`), agrees with level 1 at any admissible radius (`Fderiv_fixed`; level 1
  differentiates `F` on `‖z‖ < R/2`, `fs1_deriv`), and is itself differentiable everywhere
  (`Fderiv_holo`). `Hc` is the `CcontC` witness from `HFptc`.

  Transcription. `is_Cderiv` is `HasDerivAt`, `Cmod` is `‖·‖`; section hypotheses are explicit
  arguments. Lean's `fseq` carries no proof arguments, so `Fderiv` depends on `F` only and the
  Prop-valued `Definition Hc` is a theorem.

  mathlib identifications. Under the Rocq hypotheses, `Fderiv F = deriv F`
  (`Fderiv_eq_deriv`, via `CAnalyticTower.fseq_eq_iteratedDeriv`), and level 1 at any radius
  `R > 2‖z‖` is `deriv F z` (`fseq_one_eq_deriv`). Then `Fderiv_spec` is
  `DifferentiableAt.hasDerivAt` and `Fderiv_holo` is `DifferentiableOn.deriv` on `univ`
  (`differentiable_Fderiv`).

  Findings. All true as stated, none vacuous. The point of the Rocq file — a derivative
  function obtained without a description/choice principle — has no Lean analogue: mathlib's
  `deriv` uses `Classical.choice`, which the repository allows, and the two functions agree.
  `HFptc` is redundant given `HFhol` (differentiable ⇒ continuous), see `Fderiv_eq_deriv'`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CDerivHoloDisk
import TDLean.Spectral.CCutoff

namespace TDLean.Spectral.CDerivGlobal

open Complex Metric TDLean.Spectral.CSegInt TDLean.Spectral.CAnalyticTower

/-- ORACLE: spectral-theory/CDerivGlobal.v : radz. The radius `4(‖z‖ + 1)`. -/
noncomputable def radz (z : ℂ) : ℝ := 4 * (‖z‖ + 1)

/-- ORACLE: spectral-theory/CDerivGlobal.v : radz_pos. -/
theorem radz_pos (z : ℂ) : 0 < radz z := by
  unfold radz; have := norm_nonneg z; linarith

theorem norm_lt_radz_half (z : ℂ) : ‖z‖ < radz z / 2 := by
  unfold radz; have := norm_nonneg z; linarith

section Global

variable (F : ℂ → ℂ)

/-- ORACLE: spectral-theory/CDerivGlobal.v : Hc. Pointwise continuity gives `CcontC F`. -/
theorem Hc (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps) : CcontC F :=
  PerronRemovable.ptcont_CcontC F HFptc

/-- ORACLE: spectral-theory/CDerivGlobal.v : Fderiv.
Level 1 of the Cauchy-power tower, at the radius `radz z` read off the point. -/
noncomputable def Fderiv (z : ℂ) : ℂ := fseq F (radz z) 1 z

variable {F}

theorem continuous_of_ptc (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps) : Continuous F :=
  continuous_iff_continuousAt.2 fun z => (CPtcontPath.ptcont_hyp_iff F z).1 (HFptc z)

/-- Level 1 at any radius `R > 2‖z‖` is mathlib's `deriv F z`, for `F` entire. -/
theorem fseq_one_eq_deriv (hF : Differentiable ℂ F) {Rr : ℝ} {z : ℂ} (Hz : ‖z‖ < Rr / 2) :
    fseq F Rr 1 z = deriv F z := by
  rw [fseq_eq_iteratedDeriv hF.continuous hF.differentiableOn 1 Hz, iteratedDeriv_one]

/-- `Fderiv F = deriv F` for `F` entire. -/
theorem Fderiv_eq_deriv' (hF : Differentiable ℂ F) : Fderiv F = deriv F :=
  funext fun z => fseq_one_eq_deriv hF (norm_lt_radz_half z)

/-- Under the Rocq hypotheses, `Fderiv F = deriv F`. -/
theorem Fderiv_eq_deriv (HFhol : ∀ z, ∃ d, HasDerivAt F d z) : Fderiv F = deriv F :=
  Fderiv_eq_deriv' fun z => (HFhol z).choose_spec.differentiableAt

/-- `Fderiv` is entire (mathlib form). -/
theorem differentiable_Fderiv (hF : Differentiable ℂ F) : Differentiable ℂ (Fderiv F) := by
  rw [Fderiv_eq_deriv' hF]
  exact differentiableOn_univ.1 (hF.differentiableOn.deriv isOpen_univ)

/-- ORACLE: spectral-theory/CDerivGlobal.v : fs1_deriv.
At any radius `R` with `‖z‖ < R/2`, level 1 differentiates `F`. -/
theorem fs1_deriv (_HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFhol : ∀ z, ∃ d, HasDerivAt F d z) (Rr : ℝ) (_HR : 0 < Rr) (z : ℂ)
    (Hz : ‖z‖ < Rr / 2) : HasDerivAt F (fseq F Rr 1 z) z := by
  have hF : Differentiable ℂ F := fun z => (HFhol z).choose_spec.differentiableAt
  rw [fseq_one_eq_deriv hF Hz]; exact (hF z).hasDerivAt

/-- ORACLE: spectral-theory/CDerivGlobal.v : Fderiv_spec. `F'(z) = Fderiv z` everywhere. -/
theorem Fderiv_spec (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFhol : ∀ z, ∃ d, HasDerivAt F d z) (z : ℂ) : HasDerivAt F (Fderiv F z) z :=
  fs1_deriv HFptc HFhol (radz z) (radz_pos z) z (norm_lt_radz_half z)

/-- ORACLE: spectral-theory/CDerivGlobal.v : Fderiv_fixed. The radius does not matter. -/
theorem Fderiv_fixed (HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFhol : ∀ z, ∃ d, HasDerivAt F d z) (Rr : ℝ) (HR : 0 < Rr) (z : ℂ)
    (Hz : ‖z‖ < Rr / 2) : Fderiv F z = fseq F Rr 1 z :=
  CDerivUnique.is_Cderiv_unique (Fderiv_spec HFptc HFhol z) (fs1_deriv HFptc HFhol Rr HR z Hz)

/-- ORACLE: spectral-theory/CDerivGlobal.v : Fderiv_holo. `Fderiv` is differentiable
everywhere. -/
theorem Fderiv_holo (_HFptc : ∀ z eps, 0 < eps → ∃ del, 0 < del ∧
      ∀ z', ‖z' - z‖ < del → ‖F z' - F z‖ < eps)
    (HFhol : ∀ z, ∃ d, HasDerivAt F d z) (z0 : ℂ) : ∃ d, HasDerivAt (Fderiv F) d z0 :=
  ⟨_, (differentiable_Fderiv (fun z => (HFhol z).choose_spec.differentiableAt) z0).hasDerivAt⟩

end Global

/-- Non-vacuity: for `exp`, `Fderiv exp = exp`. -/
theorem Fderiv_exp : Fderiv exp = exp := by
  rw [Fderiv_eq_deriv' differentiable_exp, Complex.deriv_exp]

end TDLean.Spectral.CDerivGlobal
