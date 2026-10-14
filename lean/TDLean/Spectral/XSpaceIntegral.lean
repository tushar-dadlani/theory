/-
  TDLean.Spectral.XSpaceIntegral

  ORACLE: spectral-theory/XSpaceIntegral.v

  WHAT IS PROVED. For `L ≥ 0` and `f` continuous at every point of `[1, e^L]`:
  `∫₀^L f(eˣ) eˣ dx = ∫₁^{e^L} f(u) du` (`xspace_substitution`), as an instance of
  `ContinuousCoV.cov_continuous` with `g = g' = exp`. The supporting facts: `deriv exp = exp`,
  it is continuous, and `exp` has derivative `exp x` at `x`.

  TRANSCRIPTION. Coq's `C1_fun` record `exp_C1` (function `exp` with derivative
  `derive exp derivable_exp`) ↦ the pair `exp, exp` with `HasDerivAt exp (exp x) x`
  (DICTIONARY: `C1_fun g`); `derive f pr x` ↦ `deriv f x`; `continuity` ↦ `Continuous`;
  `RiemannInt` with witnesses `prL`, `prR` ↦ `∫ x in a..b` (`RiemannInt.RiemannInt_eq`: equal
  for every witness, so dropping them loses nothing).

  MATHLIB IDENTIFICATIONS. `derive_exp_eq` is `Real.deriv_exp`; the substitution is
  `intervalIntegral.integral_comp_mul_deriv''` (used directly in
  `xspace_substitution_uIcc`).

  FINDINGS. True as stated. The Coq file's note (the statement is left in the `C1_fun`
  shape `f (exp_C1 t) * derive exp_C1 _ t` because transporting the integrability witness
  is plumbing) does not apply here: the Lean statement is literally `f (exp t) * exp t`.
  The hypothesis `0 ≤ L` is not needed when continuity is asked on the segment between
  `1` and `e^L` (`xspace_substitution_uIcc`, every real `L`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ContinuousCoV
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace TDLean.Spectral.XSpaceIntegral

open Real Set

/-- ORACLE: spectral-theory/XSpaceIntegral.v : derive_exp_val. -/
theorem derive_exp_val (x : ℝ) : deriv exp x = exp x := by rw [Real.deriv_exp]

/-- ORACLE: spectral-theory/XSpaceIntegral.v : derive_exp_eq. -/
theorem derive_exp_eq : deriv exp = exp := Real.deriv_exp

/-- ORACLE: spectral-theory/XSpaceIntegral.v : cont_derive_exp. -/
theorem cont_derive_exp : Continuous (deriv exp) := by
  rw [derive_exp_eq]; exact continuous_exp

/-- ORACLE: spectral-theory/XSpaceIntegral.v : exp_C1. The `C1_fun` `exp` (function part). -/
noncomputable def exp_C1 : ℝ → ℝ := exp

/-- ORACLE: spectral-theory/XSpaceIntegral.v : exp_C1_val. -/
theorem exp_C1_val (x : ℝ) : exp_C1 x = exp x := rfl

/-- ORACLE: spectral-theory/XSpaceIntegral.v : exp_C1_deriv. -/
theorem exp_C1_deriv (x : ℝ) : HasDerivAt exp_C1 (exp x) x := hasDerivAt_exp x

/-- ORACLE: spectral-theory/XSpaceIntegral.v : xspace_substitution.
  `∫₀^L f(eˣ) eˣ dx = ∫₁^{e^L} f(u) du` for `L ≥ 0` and `f` continuous on `[1, e^L]`. -/
theorem xspace_substitution (f : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hcont : ∀ u, 1 ≤ u → u ≤ exp L → ContinuousAt f u) :
    ∫ t in (0 : ℝ)..L, f (exp_C1 t) * exp t = ∫ u in exp_C1 0..exp_C1 L, f u :=
  ContinuousCoV.cov_continuous exp_C1 exp exp_C1_deriv continuous_exp f 0 L hL
    (fun t h0 hL' => ⟨exp_le_exp.mpr h0, exp_le_exp.mpr hL'⟩)
    (fun u h1 h2 => hcont u (by simpa [exp_C1] using h1) (by simpa [exp_C1] using h2))

/-- Any real `L`, with `f` continuous on the segment between `1` and `e^L`. -/
theorem xspace_substitution_uIcc (f : ℝ → ℝ) (L : ℝ) (hf : ContinuousOn f (uIcc 1 (exp L))) :
    ∫ t in (0 : ℝ)..L, f (exp t) * exp t = ∫ u in (1 : ℝ)..exp L, f u := by
  have h := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := L) (f := exp)
    (f' := exp) (g := f) continuous_exp.continuousOn
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) continuous_exp.continuousOn
    (hf.mono (by simpa using exp_monotone.image_uIcc_subset (a := 0) (b := L)))
  simpa using h

end TDLean.Spectral.XSpaceIntegral
