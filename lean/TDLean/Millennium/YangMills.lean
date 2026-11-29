import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Yang–Mills existence and mass gap: the part that can be stated today

The Clay statement (A. Jaffe and E. Witten, *Quantum Yang–Mills theory*): for every compact simple
gauge group `G`, a non-trivial quantum Yang–Mills theory exists on `ℝ⁴` and has a mass gap
`Δ > 0`. "Exists" means: it satisfies axioms at least as strong as the Wightman or the
Osterwalder–Schrader (OS) axioms, and its local operators correspond at short distances to the
gauge-invariant polynomials in the curvature, as asymptotic freedom predicts.

**Only the mass-gap half can be stated faithfully, and the official statement is itself partly
informal**: Jaffe–Witten do not give a formal definition of "the quantum Yang–Mills theory for
`G`". A full formal statement would need, beyond mathlib:

1. the OS axioms: Schwinger functions as tempered distributions (mathlib has the Schwartz space
   and its dual), Euclidean covariance, reflection positivity, symmetry, clustering;
2. OS reconstruction, giving the Hilbert space, vacuum and Hamiltonian below;
3. a definition of "is Yang–Mills for `G`": a continuum limit of lattice gauge theory, or matching
   with renormalised perturbation theory. This is not settled mathematics, so any choice is a
   modelling decision.

What is stated here: the mass gap of a reconstructed theory, in semigroup form. The theory gives
a complex Hilbert space `ℋ`, a unit vacuum `Ω`, and the Euclidean time evolution
`T t = e^{−tH}`, `t ≥ 0`, with `H ≥ 0` the Hamiltonian: a semigroup of self-adjoint contractions
fixing `Ω`. **Mass gap `Δ`**: `‖T t ψ‖ ≤ e^{−tΔ} ‖ψ‖` for `ψ ⊥ Ω`. By the spectral theorem this
says `spec(H) ⊆ {0} ∪ [Δ, ∞)` with `Ω` spanning `ker H` (the vacuum is unique).

`trivial_hasMassGap` is the cautionary sanity check: the trivial theory `ℋ = ℂ Ω` has every
mass gap, vacuously. The gap condition alone says nothing; the weight of the problem is in
existence and non-triviality (items 1–3). The finite Markov chains of `Spectral/MassGap.lean`
are transfer matrices with a spectral gap in exactly this sense, on a finite lattice.
-/

namespace TDLean.Millennium.YangMills

open Real

variable {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- The Euclidean data of a reconstructed theory: vacuum and time evolution `e^{−tH}`. -/
structure EuclideanTheory (ℋ : Type*) [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    [CompleteSpace ℋ] where
  /-- the vacuum -/
  Ω : ℋ
  norm_Ω : ‖Ω‖ = 1
  /-- `T t = e^{−tH}` -/
  T : ℝ → ℋ →L[ℂ] ℋ
  T_zero : T 0 = ContinuousLinearMap.id ℂ ℋ
  T_add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = T s ∘L T t
  T_selfAdjoint : ∀ t, 0 ≤ t → IsSelfAdjoint (T t)
  T_contr : ∀ t, 0 ≤ t → ‖T t‖ ≤ 1
  T_cont : ∀ ψ : ℋ, ContinuousOn (fun t => T t ψ) (Set.Ici 0)
  T_vac : ∀ t, 0 ≤ t → T t Ω = Ω

/-- **Mass gap `Δ`**: on the orthogonal complement of the vacuum, `e^{−tH}` decays like `e^{−tΔ}`. -/
def HasMassGap (θ : EuclideanTheory ℋ) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ ψ : ℋ, inner ℂ θ.Ω ψ = 0 → ∀ t, 0 ≤ t → ‖θ.T t ψ‖ ≤ exp (-(t * Δ)) * ‖ψ‖

/-- The trivial theory: `ℋ = ℂ`, `Ω = 1`, `T t = id`. -/
noncomputable def trivialTheory : EuclideanTheory ℂ where
  Ω := 1
  norm_Ω := by simp
  T _ := ContinuousLinearMap.id ℂ ℂ
  T_zero := rfl
  T_add _ _ _ _ := rfl
  T_selfAdjoint _ _ := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_id
  T_contr _ _ := ContinuousLinearMap.norm_id_le
  T_cont _ := continuousOn_const
  T_vac _ _ := rfl

/-- **Cautionary**: the trivial theory has every positive mass gap, vacuously (`Ω^⊥ = 0`). -/
theorem trivial_hasMassGap (Δ : ℝ) (hΔ : 0 < Δ) : HasMassGap trivialTheory Δ := by
  refine ⟨hΔ, fun ψ hψ t _ => ?_⟩
  have h0 : ψ = 0 := by
    have : inner ℂ (1 : ℂ) ψ = ψ := by simp [inner]
    rw [← this]; exact hψ
  subst h0
  simp

/-- Two vacua: `ℋ = ℂ²`, `Ω = e₀`, `T t = id`, so `e₁` is a second invariant state. -/
noncomputable def twoVacua : EuclideanTheory (EuclideanSpace ℂ (Fin 2)) where
  Ω := EuclideanSpace.single 0 1
  norm_Ω := by simp
  T _ := ContinuousLinearMap.id ℂ _
  T_zero := rfl
  T_add _ _ _ _ := rfl
  T_selfAdjoint _ _ := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_id
  T_contr _ _ := ContinuousLinearMap.norm_id_le
  T_cont _ := continuousOn_const
  T_vac _ _ := rfl

/-- **The gap condition is not vacuous**: a theory with a second vacuum has no mass gap. -/
theorem twoVacua_noGap (Δ : ℝ) : ¬ HasMassGap twoVacua Δ := by
  rintro ⟨hΔ, h⟩
  have hi : inner ℂ twoVacua.Ω (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) = 0 := by
    simp [twoVacua, EuclideanSpace.inner_single_left]
  have := h _ hi 1 zero_le_one
  simp only [twoVacua, ContinuousLinearMap.id_apply, EuclideanSpace.norm_single, norm_one,
    one_mul, mul_one] at this
  have : exp (-Δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

end TDLean.Millennium.YangMills
