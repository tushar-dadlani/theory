/-
  TDLean.Millennium.CriticalLine -- what `RiemannHypothesisSpectral.v` and `Riemann.v` can honestly
  say: the critical line as a fixed set, and the Hilbert–Pólya mechanism.

  ORACLE: millennium-problems/RiemannHypothesisSpectral.v (SpectralDeterminant,
          spectral_flow_converges, RH_from_spectral_convergence, RH_from_fixed_point_condition),
          millennium-problems/Riemann.v (zeta, RH_from_kappa, RH_in_framework)

  Neither file is about `ζ`:

  * `Riemann.v` declares `Parameter zeta : C_type → C_type` with no properties and
    `Axiom RH_from_kappa : kappa zeta_cs = 1/2 → RiemannHypothesis`; the premise is arithmetic
    (`zeta_kappa_half`), so the axiom *is* RH for an arbitrary symbol (**circular**); satisfiable by
    `zeta := fun _ => (1, 0)`, which has no zeros. `not_RH_without_bridge` has a refutable premise.
  * `RiemannHypothesisSpectral.v` axiomatizes a **real function of a real variable**
    `SpectralDeterminant : ℝ → ℝ` and calls `∀ re, SD re = 0 ∧ 0 ≤ re ≤ 1 → re = 1/2` "RH"; the
    zeros of `ζ` are complex, and `ζ` has no zeros in `(0, 1)` at all. Then
    `Axiom spectral_flow_converges : SpectralZero re → 1 − re = re` is that statement verbatim
    (**circular**); the axioms are satisfiable (`SD x = (x − ½)²`, `Flow s t = s`).

  The faithful statement is `TDLean.Millennium.RH`. What the files' "fixed point of `s ↦ 1 − s`"
  becomes over ℂ (**strengthened**): the critical line is exactly the fixed set of the
  antiholomorphic involution `s ↦ 1 − s̄`, under which the zeros of `ζ` are symmetric
  (`critical_line_fixed`). And the Hilbert–Pólya mechanism the file's name alludes to: if every
  nontrivial zero is `½ + iγ` with `γ` an eigenvalue of a symmetric operator, every zero is on the
  line (`hilbert_polya_line`); the existence of such an operator is open, stated (not asserted)
  as `HilbertPolyaHyp`, relative to any zero set.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic

namespace TDLean.Millennium.CriticalLine

open Complex

/-- ORACLE: RiemannHypothesisSpectral.v : RH_from_fixed_point_condition -- **strengthened**: the
  fixed points of `s ↦ 1 − s̄` on ℂ are exactly the critical line `Re s = ½` (the files prove only
  that `½` is the unique real fixed point of `s ↦ 1 − s`). -/
theorem critical_line_fixed (s : ℂ) : 1 - (starRingEnd ℂ) s = s ↔ s.re = 1 / 2 := by
  constructor
  · intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  · intro h
    apply Complex.ext <;> simp [h]; norm_num

/-- **The Hilbert–Pólya mechanism**: an eigenvalue `γ` of a symmetric operator is real, so
  `½ + iγ` lies on the critical line. -/
theorem hilbert_polya_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {γ : ℂ} (hγ : Module.End.HasEigenvalue T γ) :
    (1 / 2 + γ * I).re = 1 / 2 := by
  have h : (starRingEnd ℂ) γ = γ := LinearMap.IsSymmetric.conj_eigenvalue_eq_self hT hγ
  have him : γ.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linarith
  simp [him]

/-- The Hilbert–Pólya hypothesis for a zero set `Z ⊆ ℂ` (e.g. the nontrivial zeros of `ζ`, from
  the Constructive tower): a symmetric operator whose eigenvalues `γ` give every zero as `½ + iγ`.
  Open for `ζ`; stated, not asserted. -/
def HilbertPolyaHyp (Z : Set ℂ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (T : E →ₗ[ℂ] E),
    T.IsSymmetric ∧ ∀ ρ ∈ Z, ∃ γ, Module.End.HasEigenvalue T γ ∧ ρ = 1 / 2 + γ * I

/-- The hypothesis implies the Riemann hypothesis for `Z`. -/
theorem rh_of_hilbertPolya {Z : Set ℂ} (h : HilbertPolyaHyp Z) : ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  obtain ⟨E, _, _, T, hT, hZ⟩ := h
  intro ρ hρ
  obtain ⟨γ, hγ, rfl⟩ := hZ ρ hρ
  exact hilbert_polya_line hT hγ

end TDLean.Millennium.CriticalLine
