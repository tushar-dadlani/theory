/-
  TDLean.Spectral.ObserverSwap

  ORACLE: spectral-theory/ObserverSwap.v

  WHAT IS PROVED. On ObserverTriad's `State = Role → ℝ`, the swap
  `S f = (f Observed, f Observer, f Observation)` is self-adjoint for `inner`
  (`S_self_adjoint`) and an involution (`S_involution`); `v0 = (1,-1,0)` is a `-1`-eigenvector,
  `vs = (1,1,0)` and `von = (0,0,1)` are `+1`-eigenvectors (`S_eig_v0`, `S_eig_vs`,
  `S_eig_von`), pairwise orthogonal (`S_ortho_*`); `-1 = val N`, `1 = val I` for INFMonoid's
  `val` (`IZR_val_N`, `IZR_val_I`, `v0_is_N_mode`, `vs_is_I_mode`); `v0` is in the kernel of
  ObserverTriad's `M` and negated by `S` (`residue_mode`); every state is
  `sym_part + anti_part`, the first fixed and the second negated (`decomposition`,
  `sym_fixed`, `anti_negated`); `observer_swap_involution` bundles ten of these. All 17 Rocq
  results are ported.

  MATHLIB IDENTIFICATIONS.
  * `Smat` is mathlib's `Matrix.swap ℝ Observer Observed`, the permutation matrix of the swap
    (`Smat_eq_toMatrix`), `Smat *ᵥ f = S f` (`Smat_mulVec`), `Smat.IsHermitian`
    (`Smat_isHermitian`), `Smat * Smat = 1` (`Smat_mul_self`).
  * `S_equiv : State ≃ₗ[ℝ] State` is the linear involution (`S_equiv_symm`), and it is
    `LinearEquiv.funCongrLeft` of the swap (`S_equiv_eq_funCongrLeft`).

  FINDINGS. All true; nothing vacuous. The header's "its spectrum is {+1, -1}" is only
  half-proved in Rocq (both values are eigenvalues); the completeness is proved here:
  `eigenvalue_classification` (any real eigenvalue with a nonzero eigenvector is `1` or `-1`).
  The "orthogonal eigenbasis" is also a basis: `eigvecs_linearIndependent`. Additionally the
  swap commutes with the measurement operator `M` (`S_comm_M`). Rocq "uses the classical
  Reals axioms"; Lean results report a subset of `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ObserverTriad
import TDLean.Spectral.INFMonoid
import Mathlib.LinearAlgebra.Matrix.Swap

namespace TDLean.Spectral.ObserverSwap

open scoped Matrix
open TDLean.Spectral.ObserverTriad Role
open Matrix (conjTranspose_apply)
open TDLean.NumberTheory (Sym3)

/-- ORACLE: spectral-theory/ObserverSwap.v : S. The observer↔observed swap. -/
def S (f : State) : State := fun r =>
  match r with
  | Observer => f Observed
  | Observed => f Observer
  | Observation => f Observation

/-- ORACLE: spectral-theory/ObserverSwap.v : S_self_adjoint. -/
theorem S_self_adjoint (f g : State) :
    ObserverTriad.inner (S f) g = ObserverTriad.inner f (S g) := by
  simp only [ObserverTriad.inner, S]; ring

/-- ORACLE: spectral-theory/ObserverSwap.v : S_involution. -/
theorem S_involution (f : State) (r : Role) : S (S f) r = f r := by
  cases r <;> rfl

/-- ORACLE: spectral-theory/ObserverSwap.v : vs. -/
def vs : State := fun r =>
  match r with
  | Observation => 0
  | _ => 1

/-- ORACLE: spectral-theory/ObserverSwap.v : von. -/
def von : State := fun r =>
  match r with
  | Observation => 1
  | _ => 0

/-- ORACLE: spectral-theory/ObserverSwap.v : S_eig_v0. -/
theorem S_eig_v0 (r : Role) : S v0 r = ObserverTriad.smul (-1) v0 r := by
  cases r <;> simp [S, v0, ObserverTriad.smul]

/-- ORACLE: spectral-theory/ObserverSwap.v : S_eig_vs. -/
theorem S_eig_vs (r : Role) : S vs r = ObserverTriad.smul 1 vs r := by
  cases r <;> simp [S, vs, ObserverTriad.smul]

/-- ORACLE: spectral-theory/ObserverSwap.v : S_eig_von. -/
theorem S_eig_von (r : Role) : S von r = ObserverTriad.smul 1 von r := by
  cases r <;> simp [S, von, ObserverTriad.smul]

/-- ORACLE: spectral-theory/ObserverSwap.v : S_ortho_v0_vs. -/
theorem S_ortho_v0_vs : ObserverTriad.inner v0 vs = 0 := by simp [ObserverTriad.inner, v0, vs]

/-- ORACLE: spectral-theory/ObserverSwap.v : S_ortho_v0_von. -/
theorem S_ortho_v0_von : ObserverTriad.inner v0 von = 0 := by simp [ObserverTriad.inner, v0, von]

/-- ORACLE: spectral-theory/ObserverSwap.v : S_ortho_vs_von. -/
theorem S_ortho_vs_von : ObserverTriad.inner vs von = 0 := by simp [ObserverTriad.inner, vs, von]

/-- ORACLE: spectral-theory/ObserverSwap.v : IZR_val_N. -/
theorem IZR_val_N : ((INFMonoid.val Sym3.N : ℤ) : ℝ) = -1 := by simp [INFMonoid.val]

/-- ORACLE: spectral-theory/ObserverSwap.v : IZR_val_I. -/
theorem IZR_val_I : ((INFMonoid.val Sym3.I : ℤ) : ℝ) = 1 := by simp [INFMonoid.val]

/-- ORACLE: spectral-theory/ObserverSwap.v : v0_is_N_mode. -/
theorem v0_is_N_mode (r : Role) :
    S v0 r = ObserverTriad.smul ((INFMonoid.val Sym3.N : ℤ) : ℝ) v0 r := by
  rw [IZR_val_N]; exact S_eig_v0 r

/-- ORACLE: spectral-theory/ObserverSwap.v : vs_is_I_mode. -/
theorem vs_is_I_mode (r : Role) :
    S vs r = ObserverTriad.smul ((INFMonoid.val Sym3.I : ℤ) : ℝ) vs r := by
  rw [IZR_val_I]; exact S_eig_vs r

/-- ORACLE: spectral-theory/ObserverSwap.v : residue_mode. `v0 ∈ ker M` and `S v0 = -v0`. -/
theorem residue_mode (r : Role) : M v0 r = 0 ∧ S v0 r = -v0 r := by
  refine ⟨?_, ?_⟩
  · rw [eig_0]; simp [ObserverTriad.smul]
  · rw [S_eig_v0]; simp [ObserverTriad.smul]

/-- ORACLE: spectral-theory/ObserverSwap.v : sym_part. -/
noncomputable def sym_part (f : State) : State := fun r => (f r + S f r) / 2

/-- ORACLE: spectral-theory/ObserverSwap.v : anti_part. -/
noncomputable def anti_part (f : State) : State := fun r => (f r - S f r) / 2

/-- ORACLE: spectral-theory/ObserverSwap.v : decomposition. -/
theorem decomposition (f : State) (r : Role) : f r = sym_part f r + anti_part f r := by
  simp only [sym_part, anti_part]; ring

/-- ORACLE: spectral-theory/ObserverSwap.v : sym_fixed. -/
theorem sym_fixed (f : State) (r : Role) : S (sym_part f) r = sym_part f r := by
  cases r <;> simp only [S, sym_part] <;> ring

/-- ORACLE: spectral-theory/ObserverSwap.v : anti_negated. -/
theorem anti_negated (f : State) (r : Role) :
    S (anti_part f) r = ObserverTriad.smul (-1) (anti_part f) r := by
  cases r <;> simp only [S, anti_part, ObserverTriad.smul] <;> ring

/-- ORACLE: spectral-theory/ObserverSwap.v : observer_swap_involution. -/
theorem observer_swap_involution :
    (∀ f g, ObserverTriad.inner (S f) g = ObserverTriad.inner f (S g))
    ∧ (∀ f r, S (S f) r = f r)
    ∧ (∀ r, S v0 r = ObserverTriad.smul (-1) v0 r)
    ∧ (∀ r, S vs r = ObserverTriad.smul 1 vs r)
    ∧ (∀ r, S von r = ObserverTriad.smul 1 von r)
    ∧ ObserverTriad.inner v0 vs = 0 ∧ ObserverTriad.inner v0 von = 0
    ∧ ObserverTriad.inner vs von = 0
    ∧ (∀ r, M v0 r = 0 ∧ S v0 r = -v0 r)
    ∧ (∀ f r, f r = sym_part f r + anti_part f r) :=
  ⟨S_self_adjoint, S_involution, S_eig_v0, S_eig_vs, S_eig_von, S_ortho_v0_vs,
    S_ortho_v0_von, S_ortho_vs_von, residue_mode, decomposition⟩

/-! ### Mathlib identifications -/

/-- The matrix of `S`: mathlib's swap (permutation) matrix of `Observer`, `Observed`. -/
def Smat : Matrix Role Role ℝ := Matrix.swap ℝ Observer Observed

theorem Smat_eq_toMatrix : Smat = (Equiv.swap Observer Observed).toPEquiv.toMatrix := rfl

theorem Smat_mulVec (f : State) : Smat *ᵥ f = S f := by
  funext r
  rw [Smat, Matrix.swap_mulVec]
  cases r <;> simp [S, Equiv.swap_apply_of_ne_of_ne]

theorem Smat_isHermitian : Smat.IsHermitian := Matrix.conjTranspose_swap _ _

theorem Smat_mul_self : Smat * Smat = 1 := Matrix.swap_mul_self _ _

/-- `S` as a linear involution of `State`. -/
def S_equiv : State ≃ₗ[ℝ] State where
  toFun := S
  invFun := S
  map_add' f g := by funext r; cases r <;> rfl
  map_smul' a f := by funext r; cases r <;> rfl
  left_inv f := funext (S_involution f)
  right_inv f := funext (S_involution f)

theorem S_equiv_symm : S_equiv.symm = S_equiv := rfl

theorem S_equiv_eq_funCongrLeft :
    S_equiv = LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap Observer Observed) := by
  ext f r
  cases r <;> simp [S_equiv, S, LinearEquiv.funCongrLeft_apply, Equiv.swap_apply_of_ne_of_ne]

/-- The swap commutes with ObserverTriad's measurement operator `M`. -/
theorem S_comm_M (f : State) : S (M f) = M (S f) := by
  funext r; cases r <;> simp only [S, M]; ring

/-- The spectrum of `S` is exactly `{1, -1}`: any real eigenvalue with a nonzero eigenvector
is `±1` (the completeness the Rocq header claims but does not prove). -/
theorem eigenvalue_classification (μ : ℝ) (f : State) (hf : f ≠ 0)
    (h : ∀ r, S f r = μ * f r) : μ = 1 ∨ μ = -1 := by
  obtain ⟨r, hr⟩ : ∃ r, f r ≠ 0 := by
    by_contra hc; push_neg at hc; exact hf (funext hc)
  have h2 : f r = μ * μ * f r := by
    have := S_involution f r
    have hS : S (S f) r = μ * S f r := by
      cases r <;> simp only [S] <;> simp only [S] at h <;> [exact h Observed;
        exact h Observer; exact h Observation]
    rw [hS, h r] at this; linarith
  have : (μ - 1) * (μ + 1) = 0 := by
    have := mul_right_cancel₀ hr (show μ * μ * f r = 1 * f r by linarith)
    linarith
  rcases mul_eq_zero.mp this with h | h
  · left; linarith
  · right; linarith

/-- The three eigenvectors are linearly independent, hence a basis of the 3-dimensional
`State`. -/
theorem eigvecs_linearIndependent : LinearIndependent ℝ ![v0, vs, von] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := congrFun hg Observer
  have h2 := congrFun hg Observed
  have h3 := congrFun hg Observation
  simp [Fin.sum_univ_three, v0, vs, von] at h1 h2 h3
  fin_cases i <;> simp <;> linarith

end TDLean.Spectral.ObserverSwap
