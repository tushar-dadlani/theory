/-
  TDLean.Spectral.GaussLeibniz

  ORACLE: spectral-theory/GaussLeibniz.v

  WHAT THE ROCQ FILE PROVES. One theorem, `leibniz_bounded`: for `0 ≤ A`, the map
  `ξ ↦ ∫_{−A}^{A} e^{−πx²} cos(2πxξ) dx` has derivative `∫_{−A}^{A} −2πx e^{−πx²} sin(2πxξ) dx`
  at every `ξ` (differentiation under a compact integral). The Rocq proof bounds the
  difference quotient with `GaussTaylor.cos_taylor_bound`.

  TRANSCRIPTION. `derivable_pt_lim` is `HasDerivAt` (`CoqReals.derivable_pt_lim_iff`);
  `RiemannInt (fcos_int s (−A) A)` and `RiemannInt (fsin_int ξ (−A) A)` are interval integrals
  for every witness (`RiemannInt.RiemannInt_eq`). `fcos` is `GaussTransform.fcos`, `fsin` is
  `GaussDerivValue.fsin`. `leibniz_bounded` is stated over `∫ x in -A..A`;
  `leibniz_bounded_coq` is the literal form (Rocq's `derivable_pt_lim`, the Rocq witness
  `fsin_int`).

  MATHLIB IDENTIFICATION. The proof is mathlib's
  `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le` (dominated by
  `2π|x|e^{−πx²}`), not the Rocq Taylor estimate. The `A → ∞` version (the whole-line
  transform) is wave 7's `GaussDerivValue.hasDerivAt_cosine_transform`, and the value of the
  derivative is `−2πξ e^{−πξ²}` (`GaussDerivValue.g_deriv_eq`, via `GaussFourier`).

  FINDINGS. True as stated. The hypothesis `0 ≤ A` is unnecessary, and so is the symmetry of
  the interval: `leibniz_interval` holds for every `a, b`. Rocq "no new axioms"; Lean
  `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.GaussTransform
import TDLean.Spectral.GaussDerivValue
import TDLean.Spectral.GaussTaylor
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace TDLean.Spectral.GaussLeibniz

open Real Filter Topology MeasureTheory TDLean.Spectral.GaussPiValue
  TDLean.Spectral.GaussTransform TDLean.Spectral.GaussDerivValue

/-- Leibniz rule on any interval `[a, b]` (either orientation):
`d/dξ ∫_a^b e^{−πx²} cos(2πxξ) dx = ∫_a^b −2πx e^{−πx²} sin(2πxξ) dx`. -/
theorem leibniz_interval (a b xi : ℝ) :
    HasDerivAt (fun s => ∫ x in a..b, fcos s x) (∫ x in a..b, fsin xi x) xi := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s x => fcos s x) (F' := fun s x => fsin s x)
    (bound := fun x => ‖2 * π * x * exp_pi x‖) (x₀ := xi) Filter.univ_mem
    (Eventually.of_forall fun s => (cont_fcos s).aestronglyMeasurable) (fcos_int xi a b)
    (cont_fsin xi).aestronglyMeasurable
    (ae_of_all _ fun x _ s _ => norm_fsin_le s x)
    (GaussDeriv.cont_deriv_integrand.norm.intervalIntegrable a b)
    (ae_of_all _ fun x _ s _ => ?_)).2
  exact hasDerivAt_cos_integrand x s

/-- ORACLE: spectral-theory/GaussLeibniz.v : leibniz_bounded.
`d/dξ ∫_{−A}^{A} e^{−πx²} cos(2πxξ) dx = ∫_{−A}^{A} −2πx e^{−πx²} sin(2πxξ) dx`.
(`0 ≤ A` is not needed: `leibniz_interval`.) -/
theorem leibniz_bounded (A xi : ℝ) (_hA : 0 ≤ A) :
    HasDerivAt (fun s => ∫ x in -A..A, fcos s x) (∫ x in -A..A, fsin xi x) xi :=
  leibniz_interval (-A) A xi

/-- `leibniz_bounded` in the literal Rocq form: Rocq's `derivable_pt_lim`, and the value is
the Rocq Riemann integral with the witness `fsin_int`. -/
theorem leibniz_bounded_coq (A xi : ℝ) (hA : 0 ≤ A) :
    CoqReals.derivable_pt_lim (fun s => ∫ x in -A..A, fcos s x) xi
      (RiemannInt.RiemannInt (fsin_int xi (-A) A)) := by
  rw [CoqReals.derivable_pt_lim_iff, RiemannInt.RiemannInt_eq]
  exact leibniz_bounded A xi hA

end TDLean.Spectral.GaussLeibniz
