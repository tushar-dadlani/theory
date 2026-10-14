/-
  TDLean.Spectral.ObserverTriad

  ORACLE: spectral-theory/ObserverTriad.v

  WHAT IS PROVED. On `State := Role → ℝ`, `Role = {Observer, Observed, Observation}`, with
  the real inner product `inner f g = Σ f r * g r`, the operator
  `M f = (f Observation, f Observation, f Observer + f Observed)` is self-adjoint
  (`M_self_adjoint`), `v0 = (1,-1,0)`, `vp = (1,1,√2)`, `vm = (1,1,-√2)` are eigenvectors for
  `0`, `√2`, `-√2` (`eig_0`, `eig_p`, `eig_m`), and they are pairwise orthogonal
  (`ortho_0p`, `ortho_0m`, `ortho_pm`); `observer_triad_hermitian` bundles all seven.

  MATHLIB IDENTIFICATIONS.
  * `inner_eq_dotProduct : inner f g = f ⬝ᵥ g`.
  * `Mmat : Matrix Role Role ℝ` is the matrix `[[0,0,1],[0,0,1],[1,1,0]]`;
    `Mmat_mulVec : Mmat *ᵥ f = M f`; `Mmat_isHermitian : Mmat.IsHermitian`
    (equivalently `Mmat_isSelfAdjoint`); and the Euclidean operator is symmetric:
    `Mmat_toEuclideanLin_isSymmetric : (Matrix.toEuclideanLin Mmat).IsSymmetric`.
  * `M_lin : State →ₗ[ℝ] State` with `M_lin = Matrix.mulVecLin Mmat`.

  FINDINGS.
  * The Rocq header says "Its real spectrum is {0, +√2, -√2}", but the file only proves that
    these three numbers ARE eigenvalues; it never proves there are no others. That
    completeness is true and proved here: `eigenvalue_classification` (every real eigenvalue
    with a nonzero eigenvector is `0`, `√2` or `-√2`).
  * "Orthogonal eigenbasis": the Rocq file proves orthogonality but not that the three
    vectors span. Proved here: `eigvecs_linearIndependent` (three pairwise-orthogonal nonzero
    vectors in a 3-dimensional space), so they are a basis.
  * Everything else is true as stated and nothing is vacuous. The Rocq development is over
    classical `R`; here over mathlib `ℝ` (tier L1).
-/
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.DeriveFintype

namespace TDLean.Spectral.ObserverTriad

open Matrix

/-- ORACLE: spectral-theory/ObserverTriad.v : Role. -/
inductive Role : Type
  | Observer
  | Observed
  | Observation
  deriving DecidableEq, Fintype

open Role

/-- ORACLE: spectral-theory/ObserverTriad.v : State. -/
abbrev State : Type := Role → ℝ

/-- ORACLE: spectral-theory/ObserverTriad.v : inner. -/
def inner (f g : State) : ℝ :=
  f Observer * g Observer + f Observed * g Observed + f Observation * g Observation

theorem univ_eq : (Finset.univ : Finset Role) = {Observer, Observed, Observation} := by
  decide

theorem sum_role (f : Role → ℝ) : ∑ r, f r = f Observer + f Observed + f Observation := by
  rw [univ_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  ring

/-- `inner` is the dot product on `Role → ℝ`. -/
theorem inner_eq_dotProduct (f g : State) : inner f g = f ⬝ᵥ g := by
  simp [inner, dotProduct, sum_role]

/-- ORACLE: spectral-theory/ObserverTriad.v : inner_sym. -/
theorem inner_sym (f g : State) : inner f g = inner g f := by
  unfold inner; ring

/-- ORACLE: spectral-theory/ObserverTriad.v : smul. -/
def smul (a : ℝ) (f : State) : State := fun r => a * f r

/-- ORACLE: spectral-theory/ObserverTriad.v : M. -/
def M (f : State) : State := fun r =>
  match r with
  | Observer => f Observation
  | Observed => f Observation
  | Observation => f Observer + f Observed

/-- ORACLE: spectral-theory/ObserverTriad.v : M_self_adjoint. -/
theorem M_self_adjoint (f g : State) : inner (M f) g = inner f (M g) := by
  simp only [inner, M]; ring

/-! ### The matrix and its bundled identifications -/

/-- The matrix of `M`: `[[0,0,1],[0,0,1],[1,1,0]]` in the order
`(Observer, Observed, Observation)`. -/
def Mmat : Matrix Role Role ℝ := Matrix.of fun i j =>
  match i, j with
  | Observer, Observation => 1
  | Observed, Observation => 1
  | Observation, Observer => 1
  | Observation, Observed => 1
  | _, _ => 0

theorem Mmat_mulVec (f : State) : Mmat *ᵥ f = M f := by
  funext r
  cases r <;> simp [Mmat, M, mulVec, dotProduct, sum_role]

/-- `M` as a bundled linear map; it is `Matrix.mulVecLin Mmat`. -/
def M_lin : State →ₗ[ℝ] State where
  toFun := M
  map_add' f g := by funext r; cases r <;> simp only [M, Pi.add_apply]; ring
  map_smul' a f := by
    funext r; cases r <;> simp only [M, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem M_lin_eq_mulVecLin : M_lin = Matrix.mulVecLin Mmat := by
  refine LinearMap.ext fun f => ?_
  rw [Matrix.mulVecLin_apply, Mmat_mulVec]; rfl

theorem Mmat_isHermitian : Mmat.IsHermitian := by
  ext i j
  cases i <;> cases j <;> simp [Mmat, conjTranspose_apply]

theorem Mmat_isSelfAdjoint : IsSelfAdjoint Mmat :=
  Matrix.isHermitian_iff_isSelfAdjoint.mp Mmat_isHermitian

theorem Mmat_toEuclideanLin_isSymmetric : (Matrix.toEuclideanLin Mmat).IsSymmetric :=
  Matrix.isHermitian_iff_isSymmetric.mp Mmat_isHermitian

/-! ### Eigenvectors -/

/-- ORACLE: spectral-theory/ObserverTriad.v : v0. -/
def v0 : State := fun r =>
  match r with
  | Observer => 1
  | Observed => -1
  | Observation => 0

/-- ORACLE: spectral-theory/ObserverTriad.v : vp. -/
noncomputable def vp : State := fun r =>
  match r with
  | Observer => 1
  | Observed => 1
  | Observation => Real.sqrt 2

/-- ORACLE: spectral-theory/ObserverTriad.v : vm. -/
noncomputable def vm : State := fun r =>
  match r with
  | Observer => 1
  | Observed => 1
  | Observation => -Real.sqrt 2

theorem sqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- ORACLE: spectral-theory/ObserverTriad.v : eig_0. -/
theorem eig_0 (r : Role) : M v0 r = smul 0 v0 r := by
  cases r <;> simp [M, v0, smul]

/-- ORACLE: spectral-theory/ObserverTriad.v : eig_p. -/
theorem eig_p (r : Role) : M vp r = smul (Real.sqrt 2) vp r := by
  cases r <;> simp [M, vp, smul]; norm_num

/-- ORACLE: spectral-theory/ObserverTriad.v : eig_m. -/
theorem eig_m (r : Role) : M vm r = smul (-Real.sqrt 2) vm r := by
  cases r <;> simp [M, vm, smul]; norm_num

/-- ORACLE: spectral-theory/ObserverTriad.v : ortho_0p. -/
theorem ortho_0p : inner v0 vp = 0 := by simp [inner, v0, vp]

/-- ORACLE: spectral-theory/ObserverTriad.v : ortho_0m. -/
theorem ortho_0m : inner v0 vm = 0 := by simp [inner, v0, vm]

/-- ORACLE: spectral-theory/ObserverTriad.v : ortho_pm. -/
theorem ortho_pm : inner vp vm = 0 := by
  simp only [inner, vp, vm, mul_neg, sqrt2_sq]; norm_num

/-- ORACLE: spectral-theory/ObserverTriad.v : observer_triad_hermitian. -/
theorem observer_triad_hermitian :
    (∀ f g, inner (M f) g = inner f (M g))
    ∧ (∀ r, M v0 r = smul 0 v0 r)
    ∧ (∀ r, M vp r = smul (Real.sqrt 2) vp r)
    ∧ (∀ r, M vm r = smul (-Real.sqrt 2) vm r)
    ∧ inner v0 vp = 0 ∧ inner v0 vm = 0 ∧ inner vp vm = 0 :=
  ⟨M_self_adjoint, eig_0, eig_p, eig_m, ortho_0p, ortho_0m, ortho_pm⟩

/-! ### What the Rocq file claims in prose but does not prove -/

/-- The spectrum is exactly `{0, √2, -√2}`: any real eigenvalue of `M` (with a nonzero
eigenvector) is one of these three. -/
theorem eigenvalue_classification (μ : ℝ) (f : State) (hf : f ≠ 0)
    (h : ∀ r, M f r = μ * f r) : μ = 0 ∨ μ = Real.sqrt 2 ∨ μ = -Real.sqrt 2 := by
  have h1 := h Observer
  have h2 := h Observed
  have h3 := h Observation
  simp only [M] at h1 h2 h3
  by_cases hz : f Observation = 0
  · left
    by_contra hμ
    apply hf
    funext r
    cases r
    · rw [hz] at h1; exact (mul_eq_zero.mp h1.symm).resolve_left hμ
    · rw [hz] at h2; exact (mul_eq_zero.mp h2.symm).resolve_left hμ
    · exact hz
  · right
    have hsq : μ ^ 2 = 2 := by
      apply mul_right_cancel₀ hz
      have : μ * (μ * f Observation) = μ * (f Observer + f Observed) := by rw [h3]
      nlinarith [this]
    have hs : μ ^ 2 = Real.sqrt 2 ^ 2 := by rw [hsq, Real.sq_sqrt (by norm_num)]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hs

/-- The three eigenvectors are linearly independent, hence (in this 3-dimensional space) a
basis: pairwise orthogonal for `inner = ⬝ᵥ` and nonzero. -/
theorem eigvecs_linearIndependent : LinearIndependent ℝ ![v0, vp, vm] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e1 := congrFun hg Observer
  have e2 := congrFun hg Observed
  have e3 := congrFun hg Observation
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.cons_val', v0, vp, vm,
    Matrix.cons_val_fin_one, smul_eq_mul, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, mul_one, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply, mul_neg,
    mul_zero, zero_add] at e1 e2 e3
  have hs : 0 < Real.sqrt 2 := by positivity
  have h12 : g 1 = g 2 := by
    have : Real.sqrt 2 * (g 1 - g 2) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hs.ne'
    linarith
  intro i
  fin_cases i <;> simp <;> linarith

end TDLean.Spectral.ObserverTriad
