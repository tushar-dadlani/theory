/-
  TDLean.Spectral.FusionKernel

  ORACLE: spectral-theory/FusionKernel.v

  WHAT IS PROVED. All three Rocq results, for the `u`-power kernel `Fpow s u = u^{-s-1}`
  (Rocq `Cpw u (-s-1)`): `gderivC s u = -s · Fpow s u` (`gderivC_Fpow`, definitional),
  `(e^t : ℂ) = Cexpf t` (`RtoC_exp_Cexpf`), and the change-of-variables kernel identity
  `Fpow s (e^t) · e^t = e^{-st}` (`Fpow_exp`, with `cexpzt` from `CExpKernel`).

  MATHLIB IDENTIFICATIONS. `Cexpf = Complex.exp` (`CexpFull.Cexpf_eq`); for `u > 0`,
  `Fpow s u = (u : ℂ)^(-s-1)` (`Fpow_eq_cpow`, via `CexpFull.Cpw_eq_cpow`).

  ADDED: THE INTEGRAL IDENTITY THE ROCQ FILE STOPS SHORT OF. The Rocq trailer says the
  cell-level identity `∫_N^{N+1} u^{-s-1} du = ∫_{ln N}^{ln(N+1)} e^{-st} dt` is blocked by
  its `Ccont` (global continuity) integral. Over mathlib's interval integral it is the
  substitution rule `intervalIntegral.integral_comp_smul_deriv'` with `u = e^t`:
  `integral_Fpow_eq_integral_cexpzt` (any `0 < A`, `0 < B`, any `s`), and its `gderivC` form
  `integral_gderivC_eq` (`∫_A^B gderivC s = -s ∫_{log A}^{log B} e^{-st} dt`).

  FINDINGS. All true as stated. `Fpow_exp` holds for every `t` without a positivity side
  condition because `e^t > 0`. Axioms: the standard three.
-/
import TDLean.Spectral.CExpKernel
import TDLean.Spectral.CZetaTerm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace TDLean.Spectral.FusionKernel

open Complex TDLean.Spectral.CexpFull TDLean.Spectral.CExpKernel TDLean.Spectral.CZetaTerm

/-- ORACLE: spectral-theory/FusionKernel.v : Fpow. The `u`-power kernel `u^{-s-1}`. -/
noncomputable def Fpow (s : ℂ) (u : ℝ) : ℂ := Cpw u (-s - 1)

/-- Bridge: for `u > 0`, `Fpow s u = (u : ℂ)^(-s-1)`. -/
theorem Fpow_eq_cpow (s : ℂ) {u : ℝ} (hu : 0 < u) : Fpow s u = (u : ℂ) ^ (-s - 1) :=
  Cpw_eq_cpow hu _

/-- ORACLE: spectral-theory/FusionKernel.v : gderivC_Fpow. -/
theorem gderivC_Fpow (s : ℂ) (u : ℝ) : gderivC s u = -s * Fpow s u := rfl

/-- ORACLE: spectral-theory/FusionKernel.v : RtoC_exp_Cexpf. -/
theorem RtoC_exp_Cexpf (t : ℝ) : ((Real.exp t : ℝ) : ℂ) = Cexpf (t : ℂ) := by
  rw [Cexpf_eq, ofReal_exp]

/-- ORACLE: spectral-theory/FusionKernel.v : Fpow_exp.
    `u^{-s-1} · du/dt = e^{-st}` under `u = e^t`. -/
theorem Fpow_exp (s : ℂ) (t : ℝ) : Fpow s (Real.exp t) * (Real.exp t : ℂ) = cexpzt (-s) t := by
  rw [Fpow, Cpw, Cexpf_eq, CoqReals.ln_of_pos (Real.exp_pos t), Real.log_exp, ofReal_exp,
    cexpzt, ← Complex.exp_add]
  congr 1; ring

/-- The integral identity (not reachable in Rocq): for `0 < A`, `0 < B`,
    `∫_A^B u^{-s-1} du = ∫_{log A}^{log B} e^{-st} dt`. -/
theorem integral_Fpow_eq_integral_cexpzt (s : ℂ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ u in A..B, Fpow s u = ∫ t in Real.log A..Real.log B, cexpzt (-s) t := by
  have hsub := intervalIntegral.integral_comp_smul_deriv' (a := Real.log A) (b := Real.log B)
    (f := Real.exp) (f' := Real.exp) (g := fun u => (u : ℂ) ^ (-s - 1))
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn ?_
  · rw [Real.exp_log hA, Real.exp_log hB] at hsub
    rw [intervalIntegral.integral_congr (g := fun u => (u : ℂ) ^ (-s - 1)) ?_, ← hsub]
    · refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Fpow_exp, Fpow_eq_cpow s (Real.exp_pos t)]
      simp only [Function.comp_apply]
      rw [← Complex.coe_smul, smul_eq_mul, mul_comm]
    · intro u hu
      have : 0 < u := by
        rcases Set.mem_uIcc.1 hu with h | h
        · exact lt_of_lt_of_le hA h.1
        · exact lt_of_lt_of_le hB h.1
      exact Fpow_eq_cpow s this
  · intro u hu
    obtain ⟨t, _, rfl⟩ := hu
    exact (continuousAt_ofReal_cpow_const _ _
      (Or.inr (by simp))).continuousWithinAt

/-- The `gderivC` form: `∫_A^B gderivC s = -s ∫_{log A}^{log B} e^{-st} dt`. -/
theorem integral_gderivC_eq (s : ℂ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∫ u in A..B, gderivC s u = -s * ∫ t in Real.log A..Real.log B, cexpzt (-s) t := by
  rw [← integral_Fpow_eq_integral_cexpzt s hA hB]
  simp only [gderivC_Fpow]
  exact intervalIntegral.integral_const_mul (-s) _

end TDLean.Spectral.FusionKernel
