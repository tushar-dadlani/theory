/-
  TDLean.Spectral.CSegCoV

  ORACLE: spectral-theory/CSegCoV.v

  What the Rocq file proves. `Cintf_cov`: the `C`-valued change of variables
  `∫ₐᵇ g'(t) · G (g t) dt = ∫_{g a}^{g b} G` for `G : R → C` continuous (`Ccont G`), the
  composite `t ↦ g'(t) G(g t)` continuous, `g` differentiable on `[a,b]` with derivative
  `g'` continuous on `[a,b]`, and `g a ≤ g t ≤ g b` on `[a,b]`; proved componentwise from
  `LocalCoV.cov_local`.

  mathlib identification. `intervalIntegral.integral_comp_smul_deriv''` (vector-valued
  substitution) with `Complex.real_smul : r • z = ↑r * z`; `Cintf = ∫` for continuous
  integrands (`CIntegral2.Cintf_eq`).

  Findings. Because `G` is continuous on all of `ℝ` (the Coq hypothesis `Ccont G`), the
  hypotheses `g a ≤ g t ≤ g b` and `Ccont (fun t ↦ g' t · G (g t))` are not needed: the
  Lean statement drops them (and is therefore stronger).
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.CIntegral2
import TDLean.Spectral.LocalCoV
import TDLean.Spectral.CDerivLine

namespace TDLean.Spectral.CSegCoV

open Set MeasureTheory

/-- ORACLE: spectral-theory/CSegCoV.v : Cintf_cov. -/
theorem Cintf_cov (G : ℝ → ℂ) (g g' : ℝ → ℝ) (a b : ℝ) (hG : Continuous G) (hab : a ≤ b)
    (hd : ∀ t, a ≤ t → t ≤ b → HasDerivAt g (g' t) t)
    (hgc : ∀ t, a ≤ t → t ≤ b → ContinuousAt g' t) :
    ∫ t in a..b, (g' t : ℂ) * G (g t) = ∫ u in g a..g b, G u := by
  have hI : ∀ {t}, t ∈ uIcc a b → a ≤ t ∧ t ≤ b := fun {t} ht => by
    rw [uIcc_of_le hab] at ht; exact ht
  have := intervalIntegral.integral_comp_smul_deriv'' (f := g) (f' := g') (g := G)
    (fun t ht => (hd t (hI ht).1 (hI ht).2).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact (hd t ht.1.le ht.2.le).hasDerivWithinAt)
    (fun t ht => (hgc t (hI ht).1 (hI ht).2).continuousWithinAt)
    hG.continuousOn
  simpa [Function.comp_def, Complex.real_smul] using this

end TDLean.Spectral.CSegCoV
