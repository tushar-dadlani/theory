/-
  TDLean.Spectral.XiNonzero

  ORACLE: spectral-theory/XiNonzero.v

  WHAT THE ROCQ FILE PROVES. `XiC 0 = ½` (`XiC_C0`, from `RiemannXiEntire.XiC_agree` at
  `s = 0`, where the factor `z(z − 1)` vanishes) and hence `XiC 0 ≠ 0` (`XiC_ne0_at0`).
  Both Rocq results are ported with their names.

  MATHLIB / REPOSITORY IDENTIFICATIONS (beyond Rocq).
  * `XiC_ne_zero_fun`: `XiC` is not the zero function (`XiC = TDLean.FE.xi`, Riemann's `ξ`).
  * `XiC_zeros_isolated`: the "discreteness of zeros" the Rocq header cites, proved: `XiC` is
    entire (`RiemannXiEntire.differentiable_XiC`), hence analytic, and by mathlib's identity
    theorem (`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`) on the connected
    set `ℂ`, every point has a punctured neighbourhood on which `XiC ≠ 0`.

  FINDINGS. Both true as stated, not vacuous. Nothing here exhibits or locates a zero of
  `XiC`; isolatedness of the zeros says nothing about whether any exist or where.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.RiemannXiEntire
import TDLean.Spectral.ComplexField
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

namespace TDLean.Spectral.XiNonzero

open Complex Filter Topology TDLean.Spectral.RiemannXiEntire

/-- ORACLE: spectral-theory/XiNonzero.v : XiC_C0. `XiC 0 = ½`. -/
theorem XiC_C0 : XiC 0 = ((2⁻¹ : ℝ) : ℂ) := by
  have h := XiC_agree 0
  push_cast at h ⊢
  simpa using h

/-- ORACLE: spectral-theory/XiNonzero.v : XiC_ne0_at0. `XiC 0 ≠ 0`. -/
theorem XiC_ne0_at0 : XiC 0 ≠ 0 := by
  rw [XiC_C0]; norm_num

/-- `XiC` is not the zero function. -/
theorem XiC_ne_zero_fun : XiC ≠ 0 := fun h => XiC_ne0_at0 (by rw [h]; rfl)

/-- **The zeros of `XiC` are isolated**: around every `z`, `XiC w ≠ 0` for all `w ≠ z` near `z`.
(Identity theorem for the entire function `XiC`, which is not identically zero.) -/
theorem XiC_zeros_isolated (z : ℂ) : ∀ᶠ w in 𝓝[≠] z, XiC w ≠ 0 := by
  have han : AnalyticOnNhd ℂ XiC Set.univ := fun w _ => differentiable_XiC.analyticAt w
  rw [← not_frequently]
  intro hfr
  have h0 := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z) (by simpa using hfr)
  exact XiC_ne0_at0 (h0 (Set.mem_univ 0))

end TDLean.Spectral.XiNonzero
