/-
  TDLean.Spectral.LocalCoV

  ORACLE: spectral-theory/LocalCoV.v

  (Ported because `CSegCoV.v` requires it.)

  What the Rocq file proves. `cov_local`: the substitution rule
  `∫ₐᵇ f (g t) g'(t) dt = ∫_{g a}^{g b} f` for `g` differentiable only on `[a,b]`
  (`derivable_pt_lim g t (g' t)`), `g'` continuous on `[a,b]`, `g a ≤ g t ≤ g b` on `[a,b]`
  and `f` continuous on `[g a, g b]`.

  mathlib identification. `derivable_pt_lim ↔ HasDerivAt`, `continuity_pt ↔ ContinuousAt`
  (`CoqReals`); the statement is `intervalIntegral.integral_comp_mul_deriv''`
  (proved once, in `ContinuousCoV.cov_core`). The Riemann witnesses `prL`, `prR` are dropped
  (both integrands are continuous on the relevant intervals).

  Findings. As for `cov_continuous`: the monotone-into-range hypothesis is only used to
  keep `g '' [a,b]` inside the interval where `f` is continuous.
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.ContinuousCoV

namespace TDLean.Spectral.LocalCoV

/-- ORACLE: spectral-theory/LocalCoV.v : cov_local. -/
theorem cov_local (g g' f : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hg : ∀ t, a ≤ t → t ≤ b → HasDerivAt g (g' t) t)
    (hg' : ∀ t, a ≤ t → t ≤ b → ContinuousAt g' t)
    (hmap : ∀ t, a ≤ t → t ≤ b → g a ≤ g t ∧ g t ≤ g b)
    (hf : ∀ u, g a ≤ u → u ≤ g b → ContinuousAt f u) :
    ∫ t in a..b, f (g t) * g' t = ∫ u in g a..g b, f u :=
  ContinuousCoV.cov_core g g' f a b hab hg hg' hmap hf

end TDLean.Spectral.LocalCoV
