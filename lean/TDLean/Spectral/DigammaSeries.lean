/-
  TDLean.Spectral.DigammaSeries

  ORACLE: spectral-theory/DigammaSeries.v

  WHAT THE ROCQ FILE PROVES. The digamma partial-fraction series on `Re z > 0`:
      `ψ(z) = Γ'/Γ (z) = −γ − 1/z − Σ_{k ≥ 1} [1/(k + z) − 1/k]`.
  With `PcL = GammaCNe0.Pc GammaCLogSum.Lf` (`z e^{γz} e^{Lf z}`):
  * `GammaC_PcL`, `PcL_is_inv`: `GammaC · PcL = 1` and `PcL = 1/GammaC` on `Re z > 0`
    (`GammaArg.GammaC_PcW`, `GammaExpLog.Cexpf_Lf`);
  * `Re_pos_ne0`; `PcL_deriv`: `PcL' = PcL · (1/z + γ + Sderiv z)` (`GammaCLogSum.L_holo`);
  * `prod_deriv_zero`: `(GammaC · PcL)' = 0` (locally constant);
  * `digamma_series`: for any derivative witness `dG` of `GammaC` at `z`,
    `digamma z dG = −(1/z + γ + Sderiv z)`; `digamma_series_explicit`: the same with
    `Sderiv z` replaced by the sum `Sv` of the series `Σ gterm k z`, `gterm k z =
    1/(k+1+z) − 1/(k+1)`. All 7 Rocq results are ported with their names.

  TRANSCRIPTION. `is_Cderiv F z d` is `HasDerivAt F d z`; `Cinv` is `⁻¹`; `RtoC gamma` is
  `(EulerMascheroni.gamma : ℂ)`; `Cseries_cv` is `CSeries.Cseries_cv`; `digamma` is
  `ExplicitFormulaDigamma.digamma` (`dG / GammaC w`). The Rocq `Notation PcL` is a local
  notation.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * **`logDeriv_Gamma_eq_series`**: `logDeriv Complex.Gamma z = −(1/z + γ + Σ' gterm k z)` on
    `Re z > 0`, with `γ = Real.eulerMascheroniConstant` (witness-free; `logDeriv Γ` is
    mathlib's `Complex.digamma` by definition, not imported: it pulls in `Gamma.Deligne`).
  * `hasSum_logDeriv_Gamma`: `Σ_k [1/(k+1) − 1/(k+1+z)] = ψ(z) + γ + 1/z` as a `HasSum`.
  * `PcL_eq_inv_Gamma`: `PcL = 1/Γ` (mathlib's `Complex.Gamma`), `GammaCNe0`.

  FINDINGS. All true as stated, none vacuous. As in `ExplicitFormulaDigamma`, `digamma z dG` is
  `Γ'/Γ` only because `dG` is required to be a derivative of `GammaC` at `z`; the identity
  holds for every such witness (derivatives are unique). Axioms: `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.GammaArg
import TDLean.Spectral.GammaExpLog
import TDLean.Spectral.GammaCNe0
import TDLean.Spectral.GammaCLogSum
import TDLean.Spectral.ExplicitFormulaDigamma

namespace TDLean.Spectral.DigammaSeries

open Complex Filter Topology
open TDLean.Spectral.GammaC (GammaC GammaC_eq_Gamma)
open TDLean.Spectral.GammaCLogSum (Lf Sderiv L_holo Sderiv_series hasSum_Sderiv Sderiv_eq_tsum)
open TDLean.Spectral.GammaCLogTerm (gterm)
open TDLean.Spectral.EulerMascheroni (gamma gamma_eq_eulerMascheroniConstant)
open TDLean.Spectral.ExplicitFormulaDigamma (digamma digamma_GammaC hasDerivAt_GammaC_deriv)
open TDLean.Spectral.CSeries (Cseries_cv)

/-- The exponential form of the reciprocal Weierstrass factor, `z e^{γz} e^{Lf z}`. -/
local notation "PcL" => GammaCNe0.Pc GammaCLogSum.Lf

/-! ## A. `Γ · PcL = 1`, and `PcL = 1/Γ` -/

/-- ORACLE: spectral-theory/DigammaSeries.v : GammaC_PcL. `GammaC z · PcL z = 1`. -/
theorem GammaC_PcL (z : ℂ) (Hz : 0 < z.re) : GammaC z * PcL z = 1 := by
  have HP : PcL z = GammaCWeierstrass.Pc z := by
    rw [GammaCNe0.Pc, GammaCWeierstrass.Pc, GammaExpLog.Cexpf_Lf z Hz]
  rw [HP]; exact GammaArg.GammaC_PcW z Hz

/-- ORACLE: spectral-theory/DigammaSeries.v : PcL_is_inv. `1/GammaC z = PcL z`. -/
theorem PcL_is_inv (z : ℂ) (Hz : 0 < z.re) : (GammaC z)⁻¹ = PcL z :=
  (eq_inv_of_mul_eq_one_right (GammaC_PcL z Hz)).symm

/-- `PcL = 1/Γ` (mathlib's `Complex.Gamma`) on `Re z > 0`. -/
theorem PcL_eq_inv_Gamma (z : ℂ) (Hz : 0 < z.re) : PcL z = (Complex.Gamma z)⁻¹ :=
  GammaCNe0.Pc_final_eq_inv_Gamma z Hz

/-! ## B. the derivative of `PcL` -/

/-- ORACLE: spectral-theory/DigammaSeries.v : Re_pos_ne0. -/
theorem Re_pos_ne0 (z : ℂ) (Hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl; simp at Hz

/-- ORACLE: spectral-theory/DigammaSeries.v : PcL_deriv.
`PcL' (z) = PcL z · (1/z + γ + Sderiv z)` on `Re z > 0`. -/
theorem PcL_deriv (z : ℂ) (Hz : 0 < z.re) :
    HasDerivAt PcL (PcL z * (z⁻¹ + (gamma : ℂ) + Sderiv z)) z := by
  have hz0 := Re_pos_ne0 z Hz
  have h1 : HasDerivAt (fun w : ℂ => (gamma : ℂ) * w) ((gamma : ℂ) * 1) z :=
    (hasDerivAt_id z).const_mul _
  have h := ((hasDerivAt_id z).mul h1.cexp).mul (L_holo z Hz).cexp
  have hf : PcL = fun w => id w * Complex.exp ((gamma : ℂ) * w) * Complex.exp (Lf w) := rfl
  rw [hf]
  convert h using 1
  simp only [id, Pi.mul_apply]
  field_simp

/-! ## C. the product is locally constant -/

/-- ORACLE: spectral-theory/DigammaSeries.v : prod_deriv_zero.
`(GammaC · PcL)' = 0` on `Re z > 0`. -/
theorem prod_deriv_zero (z : ℂ) (Hz : 0 < z.re) :
    HasDerivAt (fun w => GammaC w * PcL w) 0 z := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds Hz] with w hw using GammaC_PcL w hw

/-! ## D. the identity -/

/-- ORACLE: spectral-theory/DigammaSeries.v : digamma_series.
For `Re z > 0` and `dG` a derivative of `GammaC` at `z`:
`digamma z dG = −(1/z + γ + Sderiv z)`. -/
theorem digamma_series (z dG : ℂ) (Hz : 0 < z.re) (HdG : HasDerivAt GammaC dG z) :
    digamma z dG = -(z⁻¹ + (gamma : ℂ) + Sderiv z) := by
  set S := z⁻¹ + (gamma : ℂ) + Sderiv z
  have Hm := HdG.mul (PcL_deriv z Hz)
  have Heq := Hm.unique (prod_deriv_zero z Hz)
  have Hs : GammaC z * (PcL z * S) = S := by
    rw [← mul_assoc, GammaC_PcL z Hz, one_mul]
  rw [Hs] at Heq
  rw [digamma, PcL_is_inv z Hz]
  linear_combination Heq

/-- ORACLE: spectral-theory/DigammaSeries.v : digamma_series_explicit.
The same with the series spelled out: `Σ gterm k z` converges to some `Sv` and
`digamma z dG = −(1/z + γ + Sv)`. -/
theorem digamma_series_explicit (z dG : ℂ) (Hz : 0 < z.re) (HdG : HasDerivAt GammaC dG z) :
    ∃ Sv : ℂ, Cseries_cv (fun k => gterm k z) Sv ∧ digamma z dG = -(z⁻¹ + (gamma : ℂ) + Sv) :=
  ⟨Sderiv z, Sderiv_series z Hz, digamma_series z dG Hz HdG⟩

/-! ## Beyond Rocq: mathlib's `Γ'/Γ` -/

/-- **The digamma series, witness-free, in mathlib's terms**: on `Re z > 0`,
`logDeriv Γ z = −(1/z + γ + Σ' k, [1/(k+1+z) − 1/(k+1)])`. -/
theorem logDeriv_Gamma_eq_series (z : ℂ) (Hz : 0 < z.re) :
    logDeriv Complex.Gamma z =
      -(z⁻¹ + (Real.eulerMascheroniConstant : ℂ) + ∑' k : ℕ, gterm k z) := by
  rw [← digamma_GammaC z Hz, digamma_series z _ Hz (hasDerivAt_GammaC_deriv z Hz),
    gamma_eq_eulerMascheroniConstant, Sderiv_eq_tsum z Hz]

/-- `Σ_k [1/(k+1) − 1/(k+1+z)] = Γ'/Γ (z) + γ + 1/z` on `Re z > 0`, as a `HasSum`. -/
theorem hasSum_logDeriv_Gamma (z : ℂ) (Hz : 0 < z.re) :
    HasSum (fun k : ℕ => ((k : ℂ) + 1)⁻¹ - ((k : ℂ) + 1 + z)⁻¹)
      (logDeriv Complex.Gamma z + Real.eulerMascheroniConstant + z⁻¹) := by
  have h := (hasSum_Sderiv z Hz).neg
  have he : logDeriv Complex.Gamma z + Real.eulerMascheroniConstant + z⁻¹ = -Sderiv z := by
    rw [← digamma_GammaC z Hz, digamma_series z _ Hz (hasDerivAt_GammaC_deriv z Hz),
      gamma_eq_eulerMascheroniConstant]
    ring
  rw [he]
  convert h using 2 with k
  simp [gterm]

end TDLean.Spectral.DigammaSeries
