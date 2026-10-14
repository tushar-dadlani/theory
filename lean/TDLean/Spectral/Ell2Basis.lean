/-
  TDLean.Spectral.Ell2Basis -- the standard orthonormal basis of real ℓ² and the eigenvectors
  of the diagonal operator.

  ORACLE: spectral-theory/Ell2Basis.v

  WHAT IS PROVED. For the indicator sequence `e i n = [n = i]`: its elementary properties
  (`e_app`, `e_diag`, `e_off`, `e_bound01`), the partial sums `Σ_{n ≤ N} e i n = [i ≤ N]`
  (`sum_e_closed`), `e i ∈ ℓ²` (`Ell2_e`), the eventually-constant sequence `[i ≤ N] → 1`
  (`Un_cv_step1`), orthonormality `⟨e i, e i⟩ = 1`, `‖e i‖ = 1`, `⟨e i, e j⟩ = 0` for `i ≠ j`
  (`ip_e_diag`, `e_norm`, `ip_e_off`), and `D_a (e i) = a i · e i` pointwise (`Dmul_eigen`).
  All 11 Rocq results are ported (Rocq's membership-proof arguments `Ell2 (e i)` are dropped,
  since `Ell2.ip` is total and the statements hold without them).

  MATHLIB IDENTIFICATIONS.
  * `toL2_e : toL2 (e i) _ = lp.single 2 i 1`: `e i` is mathlib's `lp.single`.
  * `stdBasis_apply`: `e i` is the `i`-th vector of mathlib's standard `HilbertBasis` of
    `ℓ²(ℕ, ℝ)` (`HilbertBasis.ofRepr` of the identity, as in mathlib's `Inhabited`
    instance), hence `orthonormal_e : Orthonormal ℝ (toL2 ∘ e)`
    (mathlib's `HilbertBasis.orthonormal`; `ip_e_diag`/`ip_e_off` are its two halves under
    `Ell2.ip_coe`). This is also the *totality* the Rocq file leaves as "the natural next
    increment": `hasSum_repr_e` is mathlib's `HilbertBasis.hasSum_repr`, `f = Σ fᵢ e i`
    in ℓ² norm, for every `f ∈ ℓ²` (Parseval follows in mathlib).
  * `DmulL_hasEigenvector : Module.End.HasEigenvector (DmulL a M Ha) (a i) (e i)` on
    `lp _ 2`, hence `a i ∈ spectrum ℝ (DmulL a M Ha)` (`mem_spectrum_DmulL`): the Rocq
    file's claim "{a(i)} lies in the spectrum" is proved here in mathlib's sense; Rocq proves
    only the pointwise eigen-equation.

  FINDINGS. All statements are true as stated; nothing vacuous. The Rocq hypotheses
  `Ell2 (e i)` in `ip_e_diag`, `e_norm`, `ip_e_off` are redundant (they are `Ell2_e`).
  Axioms: Rocq inherits classical Reals + functional extensionality; Lean
  `[propext, Classical.choice, Quot.sound]` (L1).
-/
import TDLean.Spectral.Ell2
import TDLean.Spectral.Ell2Operator
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace TDLean.Spectral.Ell2Basis

open Filter Topology Finset TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator

/-- Rocq `e`: the indicator sequence at `i`. -/
def e (i : ℕ) : ℕ → ℝ := fun n => if n = i then 1 else 0

/-- ORACLE: spectral-theory/Ell2Basis.v : e_app. -/
theorem e_app (i n : ℕ) : e i n = if n = i then 1 else 0 := rfl

/-- ORACLE: spectral-theory/Ell2Basis.v : e_diag. -/
theorem e_diag (i : ℕ) : e i i = 1 := by simp [e]

/-- ORACLE: spectral-theory/Ell2Basis.v : e_off. -/
theorem e_off (i n : ℕ) (h : n ≠ i) : e i n = 0 := by simp [e, h]

/-- ORACLE: spectral-theory/Ell2Basis.v : e_bound01. -/
theorem e_bound01 (i n : ℕ) : e i n = 0 ∨ e i n = 1 := by
  unfold e; split_ifs <;> simp

/-- ORACLE: spectral-theory/Ell2Basis.v : sum_e_closed. `Σ_{n ≤ N} [n = i] = [i ≤ N]`. -/
theorem sum_e_closed (i N : ℕ) : ∑ n ∈ range (N + 1), e i n = if i ≤ N then 1 else 0 := by
  simp [e, Finset.sum_ite_eq']

theorem e_sq (i n : ℕ) : e i n ^ 2 = e i n := by
  rcases e_bound01 i n with h | h <;> rw [h] <;> norm_num

/-- ORACLE: spectral-theory/Ell2Basis.v : Ell2_e. -/
theorem Ell2_e (i : ℕ) : Ell2 (e i) := by
  refine Summable_of_bounded 1 (fun n => sq_nonneg _) (fun N => ?_)
  simp_rw [e_sq, sum_e_closed]
  split_ifs <;> norm_num

/-- ORACLE: spectral-theory/Ell2Basis.v : Un_cv_step1. -/
theorem Un_cv_step1 (i : ℕ) :
    Tendsto (fun N : ℕ => if i ≤ N then (1 : ℝ) else 0) atTop (𝓝 1) :=
  tendsto_const_nhds.congr' (eventually_atTop.2 ⟨i, fun N hN => by simp [hN]⟩)

/-- ORACLE: spectral-theory/Ell2Basis.v : ip_e_diag. Normalisation `⟨e i, e i⟩ = 1`. -/
theorem ip_e_diag (i : ℕ) : ip (e i) (e i) = 1 := by
  refine (ip_pi (Ell2_e i) (Ell2_e i) ?_).symm
  refine (Un_cv_step1 i).congr fun N => ?_
  rw [← sum_e_closed]
  exact sum_congr rfl fun n _ => by rw [← sq, e_sq]

/-- ORACLE: spectral-theory/Ell2Basis.v : e_norm. -/
theorem e_norm (i : ℕ) : l2norm (e i) = 1 := by
  rw [l2norm, ip_e_diag, Real.sqrt_one]

/-- ORACLE: spectral-theory/Ell2Basis.v : ip_e_off. Orthogonality. -/
theorem ip_e_off (i j : ℕ) (hij : i ≠ j) : ip (e i) (e j) = 0 := by
  refine (ip_pi (Ell2_e i) (Ell2_e j) ?_).symm
  refine tendsto_const_nhds.congr fun N => ?_
  symm
  refine sum_eq_zero fun k _ => ?_
  by_cases hki : k = i
  · subst hki; rw [e_off j k hij, mul_zero]
  · rw [e_off i k hki, zero_mul]

/-- ORACLE: spectral-theory/Ell2Basis.v : Dmul_eigen. `D_a (e i) = a i · e i`. -/
theorem Dmul_eigen (a : ℕ → ℝ) (i n : ℕ) : Dmul a (e i) n = a i * e i n := by
  by_cases h : n = i
  · subst h; rfl
  · rw [Dmul, e_off i n h]; ring

/-! ## mathlib: `lp.single`, the standard Hilbert basis, eigenvectors -/

/-- `e i` is mathlib's `lp.single 2 i 1`. -/
theorem toL2_e (i : ℕ) : toL2 (e i) (Ell2_e i) = lp.single 2 i (1 : ℝ) := by
  ext n
  simp only [toL2, lp.single_apply, Pi.single_apply, e]

/-- The standard Hilbert basis of `ℓ²(ℕ, ℝ)`. -/
noncomputable def stdBasis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)

/-- `e i` is the `i`-th vector of mathlib's standard `HilbertBasis` of `ℓ²(ℕ, ℝ)`. -/
theorem stdBasis_apply (i : ℕ) : stdBasis i = toL2 (e i) (Ell2_e i) := by
  rw [toL2_e, ← stdBasis.repr_symm_single]
  rfl

/-- `{e i}` is orthonormal in mathlib's sense. -/
theorem orthonormal_e : Orthonormal ℝ (fun i => toL2 (e i) (Ell2_e i)) := by
  have := stdBasis.orthonormal
  simpa [funext stdBasis_apply] using this

/-- Totality (absent from Rocq): every `f ∈ ℓ²` is the ℓ²-convergent sum `Σ fᵢ e i`. -/
theorem hasSum_repr_e (f : lp (fun _ : ℕ => ℝ) 2) :
    HasSum (fun i => stdBasis.repr f i • toL2 (e i) (Ell2_e i)) f := by
  simpa [stdBasis_apply] using stdBasis.hasSum_repr f

/-- `e i` is an eigenvector of `D_a` (mathlib's `Module.End.HasEigenvector`). -/
theorem DmulL_hasEigenvector (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) (i : ℕ) :
    Module.End.HasEigenvector (DmulL a M Ha : Module.End ℝ (lp (fun _ : ℕ => ℝ) 2)) (a i)
      (toL2 (e i) (Ell2_e i)) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  refine ⟨?_, fun h => ?_⟩
  · ext n
    change Dmul a (e i) n = a i * e i n
    exact Dmul_eigen a i n
  · have h0 : (toL2 (e i) (Ell2_e i) : ℕ → ℝ) i = (0 : lp (fun _ : ℕ => ℝ) 2) i := by rw [h]
    have h1 : (toL2 (e i) (Ell2_e i) : ℕ → ℝ) i = 1 := e_diag i
    rw [h1, lp.coeFn_zero] at h0
    exact one_ne_zero h0

/-- Each `a i` lies in the spectrum of `D_a` on ℓ². -/
theorem mem_spectrum_DmulL (a : ℕ → ℝ) (M : ℝ) (Ha : ∀ n, |a n| ≤ M) (i : ℕ) :
    a i ∈ spectrum ℝ (DmulL a M Ha : Module.End ℝ (lp (fun _ : ℕ => ℝ) 2)) :=
  (Module.End.hasEigenvalue_of_hasEigenvector (DmulL_hasEigenvector a M Ha i)).mem_spectrum

end TDLean.Spectral.Ell2Basis
