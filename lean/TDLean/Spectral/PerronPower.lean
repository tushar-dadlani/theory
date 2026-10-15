/-
  TDLean.Spectral.PerronPower

  ORACLE: spectral-theory/PerronPower.v

  WHAT THE ROCQ FILE PROVES. The Perron kernel `Kperron y s = y^s / s` (with Rocq's
  `Cpw y s = exp (s · ln y)`), `y^0 = 1` (`Cpw_exp0`), continuity of `y^s` and of
  `ln y · y^s` along paths (`CcontC_Cpw`, `CcontC_Fp`), that `ln y · y^s` is differentiable
  (`Fp_deriv`) hence ε–δ continuous (`Fp_pcont`), and, by Cauchy's formula at the centre
  (`CUnifCont.cauchy_formula_full`), the residue on a circle (`perron_residue_circle`):
    `∫₀^{2π} y^{arc R u} (arc R u)⁻¹ arc' R u du = 2πi`   (`y > 0`, `R > 0`).
  All 6 Rocq results and the definition `Kperron` are ported with their names.

  TRANSCRIPTION (`DICTIONARY.md`). `Cpw` is `CexpFull.Cpw`, `ln` is `CoqReals.ln`, `is_Cderiv`
  is `HasDerivAt`, `CcontC` is `CSegInt.CcontC`, `Ccont` is `CIntegral2.Ccont`, `pathint`,
  `arc`, `arc'` are `CPathIntegral`'s, `Cmod` is `‖·‖`, `Cinv` is `⁻¹`, `mkC 0 (2π)` is
  `⟨0, 2π⟩`.

  MATHLIB IDENTIFICATIONS (beyond Rocq).
  * `Kperron_eq_cpow`: for `y > 0`, `Kperron y s = (y : ℂ) ^ s / s` (mathlib `cpow`).
  * `perron_residue_circleIntegral`: `∮ z in C(0, R), (y : ℂ) ^ z / z = 2πi` for `y > 0`,
    `R > 0`, with no continuity hypothesis.
  * `perron_residue_circle_all`: the transcribed residue identity for **every** real `y`.

  FINDINGS. All true as stated, none vacuous. The hypothesis `0 < y` of `Fp_deriv`, `Fp_pcont`
  and `perron_residue_circle` is unnecessary for the transcribed statements: Rocq's `ln y = 0`
  for `y ≤ 0`, so there `Cpw y ≡ 1` and the residue is still `2πi`; the hypothesis matters only
  for reading `Cpw y` as the complex power `y^s`. The hypothesis `Hpf` is always satisfied for
  `R > 0` (the integrand is continuous). Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CUnifCont
import TDLean.Spectral.CPower
import TDLean.Spectral.CHoloCalculus

namespace TDLean.Spectral.PerronPower

open Complex Set TDLean.Spectral.CexpFull TDLean.Spectral.CoqReals TDLean.Spectral.CIntegral2
  TDLean.Spectral.CPathIntegral TDLean.Spectral.CSegInt TDLean.Spectral.CUnifCont

/-- ORACLE (definition): spectral-theory/PerronPower.v : Kperron.
The Perron kernel `y^s · s⁻¹`. -/
noncomputable def Kperron (y : ℝ) (s : ℂ) : ℂ := Cpw y s * s⁻¹

/-- For `y > 0` the kernel is mathlib's `(y : ℂ) ^ s / s`. -/
theorem Kperron_eq_cpow {y : ℝ} (hy : 0 < y) (s : ℂ) : Kperron y s = (y : ℂ) ^ s / s := by
  rw [Kperron, Cpw_eq_cpow hy, div_eq_mul_inv]

/-- ORACLE: spectral-theory/PerronPower.v : Cpw_exp0. `y^0 = 1`, every real `y`. -/
theorem Cpw_exp0 (y : ℝ) : Cpw y 0 = 1 := by
  rw [CPower.Cpw_eq_exp, zero_mul, Complex.exp_zero]

/-- `y ↦ Cpw y s` is entire in `s`, every real `y`. -/
theorem differentiable_Cpw (y : ℝ) : Differentiable ℂ (Cpw y) := fun z =>
  (CPower.Cpw_deriv_all y z).differentiableAt

/-- ORACLE: spectral-theory/PerronPower.v : CcontC_Cpw. -/
theorem CcontC_Cpw (y : ℝ) : CcontC (Cpw y) :=
  CcontC_of_continuous (differentiable_Cpw y).continuous

/-- ORACLE: spectral-theory/PerronPower.v : CcontC_Fp. -/
theorem CcontC_Fp (y : ℝ) : CcontC fun z => (ln y : ℂ) * Cpw y z :=
  CcontC_of_continuous (continuous_const.mul (differentiable_Cpw y).continuous)

/-- ORACLE: spectral-theory/PerronPower.v : Fp_deriv.
`d/dz (ln y · y^z) = ln y · (ln y · y^z)`. The hypothesis `0 < y` is unused (see header). -/
theorem Fp_deriv (y : ℝ) (_Hy : 0 < y) (z : ℂ) :
    HasDerivAt (fun z => (ln y : ℂ) * Cpw y z) ((ln y : ℂ) * ((ln y : ℂ) * Cpw y z)) z :=
  (CPower.Cpw_deriv_all y z).const_mul _

/-- ORACLE: spectral-theory/PerronPower.v : Fp_pcont.
ε–δ continuity of `z ↦ ln y · y^z` at every point (`CUnifCont.PCont`). -/
theorem Fp_pcont (y : ℝ) (Hy : 0 < y) :
    ∀ w eps, 0 < eps → ∃ del, 0 < del ∧ ∀ w', ‖w' - w‖ < del →
      ‖(ln y : ℂ) * Cpw y w' - (ln y : ℂ) * Cpw y w‖ < eps := by
  intro w eps heps
  obtain ⟨del, hdel, H⟩ := CHoloCalculus.is_Cderiv_cont (Fp_deriv y Hy w) eps heps
  refine ⟨del, hdel, fun w' hw' => ?_⟩
  have := H (w' - w) hw'
  rwa [add_sub_cancel] at this

/-- ORACLE: spectral-theory/PerronPower.v : perron_residue_circle.
`∫₀^{2π} y^{arc R u} · (arc R u)⁻¹ · arc' R u du = 2πi` for `y > 0`, `R > 0`. -/
theorem perron_residue_circle (y : ℝ) (Hy : 0 < y) (R : ℝ) (HR : 0 < R)
    (Hpf : Ccont fun u => Cpw y (arc R u) * (arc R u)⁻¹ * arc' R u) :
    pathint (arc R) (arc' R) (fun z => Cpw y z * z⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ := by
  rw [cauchy_formula_full (Cpw y) (fun z => (ln y : ℂ) * Cpw y z) (CcontC_Cpw y) (CcontC_Fp y)
    (fun z => CPower.Cpw_deriv_all y z) (Fp_pcont y Hy) R HR Hpf, Cpw_exp0, mul_one]

/-- `perron_residue_circle` for every real `y` (Rocq's `ln y = 0` for `y ≤ 0`). -/
theorem perron_residue_circle_all (y : ℝ) (R : ℝ) (HR : 0 < R)
    (Hpf : Ccont fun u => Cpw y (arc R u) * (arc R u)⁻¹ * arc' R u) :
    pathint (arc R) (arc' R) (fun z => Cpw y z * z⁻¹) 0 (2 * Real.pi) = ⟨0, 2 * Real.pi⟩ := by
  have hp : PCont fun z => (ln y : ℂ) * Cpw y z :=
    (PCont_iff _).2 (continuous_const.mul (differentiable_Cpw y).continuous)
  rw [cauchy_formula_full (Cpw y) (fun z => (ln y : ℂ) * Cpw y z) (CcontC_Cpw y) (CcontC_Fp y)
    (fun z => CPower.Cpw_deriv_all y z) hp R HR Hpf, Cpw_exp0, mul_one]

/-- **The Perron residue, mathlib form**: `∮ z in C(0, R), y^z / z = 2πi` for `y > 0`,
`R > 0` (mathlib `cpow`, `circleIntegral`; no continuity hypothesis). -/
theorem perron_residue_circleIntegral {y : ℝ} (hy : 0 < y) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(0, R), (y : ℂ) ^ z / z) = 2 * Real.pi * I := by
  have hF : Differentiable ℂ fun z : ℂ => (y : ℂ) ^ z := by
    have : (fun z : ℂ => (y : ℂ) ^ z) = Cpw y := funext fun z => (Cpw_eq_cpow hy z).symm
    rw [this]; exact differentiable_Cpw y
  have h := cauchy_formula_full_circleIntegral hF R hR
  simp only [cpow_zero, mul_one] at h
  simpa only [div_eq_mul_inv] using h

end TDLean.Spectral.PerronPower
