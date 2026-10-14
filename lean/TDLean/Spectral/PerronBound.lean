/-
  TDLean.Spectral.PerronBound

  ORACLE: spectral-theory/PerronBound.v

  WHAT IS PROVED. Both Rocq results, over mathlib:
  * `Cintf_mod_le2`: `‖∫ x in a..b, f x‖ ≤ 2 ∫ x in a..b, ‖f x‖` for continuous
    `f : ℝ → ℂ` and `a ≤ b` (`Cintf_mod_le2_coq`: the Rocq statement literally, with `Cintf`
    and the Rocq Riemann integral of `Cmod ∘ f` for any integrability witness);
  * `Rpower_exp_deriv`: `HasDerivAt (fun s ↦ y ^ s) (log y * y ^ s₀) s₀` for `y > 0`
    (`Rpower_exp_deriv_coq`: with Rocq's `Rpower`, `ln`, `derivable_pt_lim`).

  MATHLIB IDENTIFICATION. `Cintf` = `intervalIntegral` (`CIntegral2.Cintf_eq`), `Cmod` =
  `‖·‖`, `RiemannInt` = `intervalIntegral` (`RiemannInt.RiemannInt_eq`), `Rpower` = `rpow`
  for a positive base (`CoqReals.Rpower_eq_rpow`). The sharp triangle inequality is
  `intervalIntegral.norm_integral_le_integral_norm`; the exponent derivative is
  `Real.hasStrictDerivAt_const_rpow`.

  FINDINGS. Both true. The factor `2` in `Cintf_mod_le2` is the Re/Im artifact again:
  `Cintf_mod_le_sharp` has factor `1` (and needs no continuity). Lean: `[propext,
  Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.RiemannInt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace TDLean.Spectral.PerronBound

open Real TDLean.Spectral.CIntegral2 TDLean.Spectral.CoqReals

/-- The sharp triangle inequality for a complex interval integral. -/
theorem Cintf_mod_le_sharp (f : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b) :
    ‖∫ x in a..b, f x‖ ≤ ∫ x in a..b, ‖f x‖ :=
  intervalIntegral.norm_integral_le_integral_norm hab

/-- ORACLE: spectral-theory/PerronBound.v : Cintf_mod_le2. The complex-integral triangle
inequality with the Rocq factor `2` (sharp: `Cintf_mod_le_sharp`). -/
theorem Cintf_mod_le2 (f : ℝ → ℂ) (_hf : Continuous f) (a b : ℝ) (hab : a ≤ b) :
    ‖∫ x in a..b, f x‖ ≤ 2 * ∫ x in a..b, ‖f x‖ := by
  have h := Cintf_mod_le_sharp f a b hab
  have : 0 ≤ ∫ x in a..b, ‖f x‖ := intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  linarith

/-- `Cintf_mod_le2` with Rocq's `Cintf` and its Riemann integral of `Cmod ∘ f`, literally. -/
theorem Cintf_mod_le2_coq (f : ℝ → ℂ) (hf : Ccont f) (a b : ℝ)
    (Hcm : TDLean.Spectral.RiemannInt.Riemann_integrable (fun u => ‖f u‖) a b) (hab : a ≤ b) :
    ‖Cintf f a b‖ ≤ 2 * TDLean.Spectral.RiemannInt.RiemannInt Hcm := by
  rw [Cintf_eq hf, TDLean.Spectral.RiemannInt.RiemannInt_eq]
  exact Cintf_mod_le2 f ((Ccont_iff f).1 hf) a b hab

/-- ORACLE: spectral-theory/PerronBound.v : Rpower_exp_deriv. `d/ds y^s = log y · y^s`. -/
theorem Rpower_exp_deriv (y s0 : ℝ) (hy : 0 < y) :
    HasDerivAt (fun s => y ^ s) (log y * y ^ s0) s0 := by
  rw [mul_comm]; exact (Real.hasStrictDerivAt_const_rpow hy s0).hasDerivAt

/-- `Rpower_exp_deriv` in Rocq's vocabulary (`Rpower`, `ln`, `derivable_pt_lim`). -/
theorem Rpower_exp_deriv_coq (y s0 : ℝ) (hy : 0 < y) :
    derivable_pt_lim (fun s => Rpower y s) s0 (ln y * Rpower y s0) := by
  rw [derivable_pt_lim_iff, ln_of_pos hy, Rpower_eq_rpow hy]
  simp only [Rpower_eq_rpow hy]
  exact Rpower_exp_deriv y s0 hy

end TDLean.Spectral.PerronBound
