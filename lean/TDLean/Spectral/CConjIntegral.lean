/-
  TDLean.Spectral.CConjIntegral

  ORACLE: spectral-theory/CConjIntegral.v

  What the Rocq file proves. `∫ (-g) = -∫ g` for Riemann integrals (`RiemannInt_opp`);
  conjugation preserves continuity (`Ccont_conj`); `∫ conj f = conj (∫ f)` for continuous
  `f : ℝ → ℂ` (`Cintf_conj`) and the weighted form `∫ conj g · conj v = conj (∫ g v)`
  (`Cintf_conj_weighted`), with the corollaries that the conjugate integral vanishes when the
  original does (`Cintf_conj_zero`, `Cintf_conj_weighted_zero`); and
  `Re w = ½ (w + conj w)` (`Re_half_sum`).

  mathlib identification. `Cintf f a b = ∫ x in a..b, f x` (`CIntegral2.Cintf_eq`),
  `RiemannInt pr = ∫ x in a..b, g x` for every witness (`RiemannInt.RiemannInt_eq`),
  `Cconj = starRingEnd ℂ`, `Ccont ↔ Continuous`. `RiemannInt_opp` is
  `intervalIntegral.integral_neg`; `Cintf_conj` is the interval form of mathlib's
  `integral_conj` (Bochner integral commutes with the continuous ℝ-linear `conj`);
  `Re_half_sum` is `Complex.re_eq_add_conj`.

  Findings. Every continuity hypothesis is unnecessary: `Cintf_conj`, `Cintf_conj_weighted`
  and the zero corollaries hold for all `f, g, v : ℝ → ℂ` (non-integrable integrands have
  integral `0` on both sides), and the Lean statements carry no hypothesis. The Rocq
  `RiemannInt_opp` takes integrability witnesses only because Rocq's `RiemannInt` needs one;
  the literal witness form is `RiemannInt_opp_coq`. No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.RiemannInt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace TDLean.Spectral.CConjIntegral

open MeasureTheory ComplexConjugate

/-- ORACLE: spectral-theory/CConjIntegral.v : RiemannInt_opp.
Over mathlib's interval integral; no integrability needed (`intervalIntegral.integral_neg`). -/
theorem RiemannInt_opp (g : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, -g x = -∫ x in a..b, g x :=
  intervalIntegral.integral_neg

/-- The literal Rocq statement, with Rocq-Riemann integrability witnesses. -/
theorem RiemannInt_opp_coq (g : ℝ → ℝ) (a b : ℝ) (pr : RiemannInt.Riemann_integrable g a b)
    (pr' : RiemannInt.Riemann_integrable (fun x => -g x) a b) :
    RiemannInt.RiemannInt pr' = -RiemannInt.RiemannInt pr := by
  rw [RiemannInt.RiemannInt_eq, RiemannInt.RiemannInt_eq, RiemannInt_opp]

/-- ORACLE: spectral-theory/CConjIntegral.v : Ccont_conj. -/
theorem Ccont_conj {f : ℝ → ℂ} (hf : Continuous f) : Continuous fun t => conj (f t) :=
  Complex.continuous_conj.comp hf

/-- ORACLE: spectral-theory/CConjIntegral.v : Cintf_conj.
No continuity hypothesis is needed. -/
theorem Cintf_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ t in a..b, conj (f t) = conj (∫ t in a..b, f t) := by
  simp only [intervalIntegral, map_sub]
  exact congrArg₂ (· - ·) integral_conj integral_conj

/-- `Cintf_conj` for the Rocq `Cintf` (componentwise integral), under `Ccont`. -/
theorem Cintf_conj_Cintf {f : ℝ → ℂ} (hf : CIntegral2.Ccont f) (a b : ℝ) :
    CIntegral2.Cintf (fun t => conj (f t)) a b = conj (CIntegral2.Cintf f a b) := by
  have hf' := (CIntegral2.Ccont_iff f).1 hf
  rw [CIntegral2.Cintf_eq hf, CIntegral2.Cintf_eq ((CIntegral2.Ccont_iff _).2 (Ccont_conj hf')),
    Cintf_conj]

/-- ORACLE: spectral-theory/CConjIntegral.v : Cintf_conj_zero. -/
theorem Cintf_conj_zero (f : ℝ → ℂ) (a b : ℝ) (hz : ∫ t in a..b, f t = 0) :
    ∫ t in a..b, conj (f t) = 0 := by
  rw [Cintf_conj, hz, map_zero]

/-- ORACLE: spectral-theory/CConjIntegral.v : Re_half_sum. -/
theorem Re_half_sum (w : ℂ) : (w.re : ℂ) = ((2⁻¹ : ℝ) : ℂ) * (w + conj w) := by
  rw [Complex.re_eq_add_conj]; push_cast; ring

/-- ORACLE: spectral-theory/CConjIntegral.v : Cintf_conj_weighted.
No continuity hypothesis is needed. -/
theorem Cintf_conj_weighted (g v : ℝ → ℂ) (a b : ℝ) :
    ∫ t in a..b, conj (g t) * conj (v t) = conj (∫ t in a..b, g t * v t) := by
  rw [← Cintf_conj]; simp only [map_mul]

/-- ORACLE: spectral-theory/CConjIntegral.v : Cintf_conj_weighted_zero. -/
theorem Cintf_conj_weighted_zero (g v : ℝ → ℂ) (a b : ℝ)
    (hz : ∫ t in a..b, g t * v t = 0) : ∫ t in a..b, conj (g t) * conj (v t) = 0 := by
  rw [Cintf_conj_weighted, hz, map_zero]

end TDLean.Spectral.CConjIntegral
