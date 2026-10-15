/-
  TDLean.Spectral.ExplicitFormulaDigamma

  ORACLE: spectral-theory/ExplicitFormulaDigamma.v

  WHAT THE ROCQ FILE PROVES. The `Γ(z/2)` factor of the completed ζ and its log-derivative:
  * `Rehalf_pos`: `Re (z/2) > 0` for `Re z > 0`; `gammahalf_ne0`: `GammaC (z/2) ≠ 0` there;
  * `gammahalf_deriv`: if `GammaC` has derivative `dG` at `z/2` then `w ↦ GammaC (w/2)` has
    derivative `½ dG` at `z` (chain rule, `Cderiv_comp_affine`);
  * `digamma w dG := dG / GammaC w` (a definition parametrised by the derivative witness);
  * `gammahalf_logderiv`: `(½ dG) / GammaC (z/2) = ½ · digamma (z/2) dG` (ring);
  * `gammahalf_deriv_logform`: the derivative of `GammaC (w/2)` at `z` is
    `(½ digamma (z/2) dG) · GammaC (z/2)` (uses `gammahalf_ne0`).
  All 5 Rocq results and the definition `digamma` are ported with their names.

  TRANSCRIPTION. `is_Cderiv F z d` is `HasDerivAt F d z` (DICTIONARY, exact);
  `halfz z = ½ z + 0` (`CZetaXiComplex.halfz`); `Cinv` is `⁻¹`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `digamma_eq_logDeriv`: for `Re w > 0` and `HasDerivAt GammaC dG w`, the Rocq
    `digamma w dG` is `logDeriv Complex.Gamma w`, which is mathlib's `Complex.digamma w` by
    definition (that file is not imported: it pulls in the banned `Gamma.Deligne`).
  * `digamma_GammaC`: the witness is not needed: `dG = deriv Complex.Gamma w` always works.
  * `logDeriv_Gamma_half`: `logDeriv (w ↦ Γ(w/2)) z = ½ · logDeriv Γ (z/2)` on `Re z > 0`.

  FINDINGS. All true. `digamma` is the digamma function only when `dG` is `Γ'(w)`: for an
  arbitrary `dG` it is just `dG / GammaC w`, and `gammahalf_logderiv` is a ring identity valid
  for every `dG` and `z` (no hypothesis). The remaining bridge term (ξ'/ξ via a Hadamard
  product) is not in this file. Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CZetaXiComplex
import TDLean.Spectral.CZetaDeriv2
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.Holomorphic
import Mathlib.Analysis.Calculus.LogDeriv

namespace TDLean.Spectral.ExplicitFormulaDigamma

open Complex
open TDLean.Spectral.GammaC (GammaC GammaC_eq_Gamma)
open TDLean.Spectral.CZetaXiComplex (halfz halfz_eq)

/-- ORACLE: spectral-theory/ExplicitFormulaDigamma.v : Rehalf_pos.
`Re (z/2) > 0` for `Re z > 0`. -/
theorem Rehalf_pos (z : ℂ) (Hz : 0 < z.re) : 0 < (halfz z).re := by
  rw [halfz_eq]; simp; linarith

/-- ORACLE: spectral-theory/ExplicitFormulaDigamma.v : gammahalf_ne0.
`GammaC (z/2) ≠ 0` for `Re z > 0`. -/
theorem gammahalf_ne0 (z : ℂ) (Hz : 0 < z.re) : GammaC (halfz z) ≠ 0 :=
  GammaCNe0.GammaC_ne0_final _ (Rehalf_pos z Hz)

/-- ORACLE: spectral-theory/ExplicitFormulaDigamma.v : gammahalf_deriv.
Chain rule: `d/dz GammaC (z/2) = ½ · dG` when `dG` is the derivative of `GammaC` at `z/2`. -/
theorem gammahalf_deriv (z dG : ℂ) (HdG : HasDerivAt GammaC dG (halfz z)) :
    HasDerivAt (fun w => GammaC (halfz w)) (((2⁻¹ : ℝ) : ℂ) * dG) z :=
  Holomorphic.Cderiv_comp_affine (a := ((2⁻¹ : ℝ) : ℂ)) (b := 0) HdG

/-- ORACLE (definition): spectral-theory/ExplicitFormulaDigamma.v : digamma.
`dG / GammaC w`; it is `Γ'/Γ` only when `dG = Γ'(w)` (`digamma_eq_logDeriv`). -/
noncomputable def digamma (w dG : ℂ) : ℂ := dG * (GammaC w)⁻¹

/-- ORACLE: spectral-theory/ExplicitFormulaDigamma.v : gammahalf_logderiv.
`(½ dG) / GammaC (z/2) = ½ · digamma (z/2) dG` (a ring identity, any `z`, `dG`). -/
theorem gammahalf_logderiv (z dG : ℂ) :
    ((2⁻¹ : ℝ) : ℂ) * dG * (GammaC (halfz z))⁻¹
      = ((2⁻¹ : ℝ) : ℂ) * digamma (halfz z) dG := by
  unfold digamma; ring

/-- ORACLE: spectral-theory/ExplicitFormulaDigamma.v : gammahalf_deriv_logform.
`d/dz GammaC (z/2) = (½ digamma (z/2) dG) · GammaC (z/2)` for `Re z > 0`. -/
theorem gammahalf_deriv_logform (z : ℂ) (Hz : 0 < z.re) (dG : ℂ)
    (HdG : HasDerivAt GammaC dG (halfz z)) :
    HasDerivAt (fun w => GammaC (halfz w))
      (((2⁻¹ : ℝ) : ℂ) * digamma (halfz z) dG * GammaC (halfz z)) z := by
  refine CZetaDeriv2.is_Cderiv_eq _ z _ _ (gammahalf_deriv z dG HdG) ?_
  have := gammahalf_ne0 z Hz
  unfold digamma; field_simp

/-! ## Beyond Rocq: the digamma function of mathlib -/

/-- Near a point of `Re w > 0`, `GammaC` agrees with `Complex.Gamma`. -/
theorem GammaC_eventuallyEq (w : ℂ) (Hw : 0 < w.re) : GammaC =ᶠ[nhds w] Complex.Gamma := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds Hw] with z hz using GammaC_eq_Gamma z hz

/-- **`digamma w dG = logDeriv Γ w`** (`= Complex.digamma w` in mathlib) whenever `dG` is the
derivative of `GammaC` at `w`, `Re w > 0`. -/
theorem digamma_eq_logDeriv (w dG : ℂ) (Hw : 0 < w.re) (HdG : HasDerivAt GammaC dG w) :
    digamma w dG = logDeriv Complex.Gamma w := by
  have h := HdG.congr_of_eventuallyEq (GammaC_eventuallyEq w Hw).symm
  rw [digamma, logDeriv_apply, h.deriv, GammaC_eq_Gamma w Hw, div_eq_mul_inv]

/-- `GammaC` has derivative `Γ'(w)` at every `Re w > 0`. -/
theorem hasDerivAt_GammaC_deriv (w : ℂ) (Hw : 0 < w.re) :
    HasDerivAt GammaC (deriv Complex.Gamma w) w := by
  have h := (GammaC.hasDerivAt_GammaC w Hw).congr_of_eventuallyEq
    (GammaC_eventuallyEq w Hw).symm
  rw [h.deriv]; exact GammaC.hasDerivAt_GammaC w Hw

/-- The witness-free digamma: `digamma w (Γ'(w)) = logDeriv Γ w` for `Re w > 0`. -/
theorem digamma_GammaC (w : ℂ) (Hw : 0 < w.re) :
    digamma w (deriv Complex.Gamma w) = logDeriv Complex.Gamma w :=
  digamma_eq_logDeriv w _ Hw (hasDerivAt_GammaC_deriv w Hw)

/-- **The Γ-half term of `ζ'/ζ`**: `logDeriv (w ↦ Γ(w/2)) z = ½ · logDeriv Γ (z/2)` for
`Re z > 0` (mathlib's `logDeriv`, `Complex.Gamma`). -/
theorem logDeriv_Gamma_half (z : ℂ) (Hz : 0 < z.re) :
    logDeriv (fun w => Complex.Gamma (w / 2)) z = 1 / 2 * logDeriv Complex.Gamma (z / 2) := by
  have hre : 0 < (z / 2).re := by simp; linarith
  have hd : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
    Complex.differentiableAt_Gamma _ fun m hm => by
      have := congrArg Complex.re hm; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hc : HasDerivAt (fun w => Complex.Gamma (w / 2)) (deriv Complex.Gamma (z / 2) * (1 / 2))
      z := by
    have := hd.hasDerivAt.comp z ((hasDerivAt_id z).div_const 2)
    simpa using this
  rw [logDeriv_apply, logDeriv_apply, hc.deriv]
  ring

/-- `gammahalf_deriv_logform` without the witness, in mathlib form: on `Re z > 0`,
`d/dz Γ(z/2) = (½ logDeriv Γ (z/2)) · Γ(z/2)`. -/
theorem Gamma_half_deriv_logform (z : ℂ) (Hz : 0 < z.re) :
    HasDerivAt (fun w => Complex.Gamma (w / 2))
      (1 / 2 * logDeriv Complex.Gamma (z / 2) * Complex.Gamma (z / 2)) z := by
  have hre : 0 < (z / 2).re := by simp; linarith
  have hd : DifferentiableAt ℂ Complex.Gamma (z / 2) :=
    Complex.differentiableAt_Gamma _ fun m hm => by
      have := congrArg Complex.re hm; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hc := hd.hasDerivAt.comp z ((hasDerivAt_id z).div_const 2)
  have hne := Complex.Gamma_ne_zero_of_re_pos hre
  convert hc using 1
  rw [logDeriv_apply]; field_simp

end TDLean.Spectral.ExplicitFormulaDigamma
