/-
  TDLean.Spectral.ObserverSpectral

  ORACLE: spectral-theory/ObserverSpectral.v

  WHAT IS PROVED. All 4 Rocq results about two operators on `ℝ³` (`Role → ℝ`): the
  "measurement" `M` (`ObserverTriad.M`, the symmetric matrix with entries
  `M(Or,On) = M(Od,On) = 1`) and the "swap" `S` (`ObserverSwap.S`, exchanging the
  first two coordinates). `MS_commute`: `M ∘ S = S ∘ M`; `S_eig_vp`, `S_eig_vm`: the
  `M`-eigenvectors `vp`, `vm` (eigenvalues `±√2`) are `S`-fixed; `commuting_observables`:
  `{v0, vp, vm}` is a joint eigenbasis (`M`: `0, √2, −√2`; `S`: `−1, 1, 1`).

  MATHLIB IDENTIFICATIONS. `M = Mmat *ᵥ ·`, `S = Smat *ᵥ ·` with `Mmat`, `Smat` Hermitian
  (`ObserverTriad.Mmat_isHermitian`, `ObserverSwap.Smat_isHermitian`); here
  `Mmat_commute_Smat : Commute Mmat Smat` (the matrix form of `MS_commute`), and
  `eigvecs_basis_linearIndependent` restates that `{v0, vp, vm}` is a basis
  (`ObserverTriad.eigvecs_linearIndependent`).

  FINDINGS. All true as stated, not vacuous. "Observables", "simultaneously measurable" are
  the Rocq file's reading; the content is a 3×3 commuting pair of real symmetric matrices.
  Axioms: Rocq uses the classical Reals axioms; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ObserverSwap

namespace TDLean.Spectral.ObserverSpectral

open TDLean.Spectral.ObserverTriad TDLean.Spectral.ObserverSwap

/-- ORACLE: spectral-theory/ObserverSpectral.v : MS_commute. -/
theorem MS_commute (f : State) (r : Role) : M (S f) r = S (M f) r := by
  rw [S_comm_M]

/-- ORACLE: spectral-theory/ObserverSpectral.v : S_eig_vp. -/
theorem S_eig_vp (r : Role) : S vp r = ObserverTriad.smul 1 vp r := by
  cases r <;> simp [S, vp, ObserverTriad.smul]

/-- ORACLE: spectral-theory/ObserverSpectral.v : S_eig_vm. -/
theorem S_eig_vm (r : Role) : S vm r = ObserverTriad.smul 1 vm r := by
  cases r <;> simp [S, vm, ObserverTriad.smul]

/-- ORACLE: spectral-theory/ObserverSpectral.v : commuting_observables. -/
theorem commuting_observables :
    (∀ f r, M (S f) r = S (M f) r)
    ∧ (∀ r, M v0 r = ObserverTriad.smul 0 v0 r) ∧ (∀ r, S v0 r = ObserverTriad.smul (-1) v0 r)
    ∧ (∀ r, M vp r = ObserverTriad.smul (Real.sqrt 2) vp r)
    ∧ (∀ r, S vp r = ObserverTriad.smul 1 vp r)
    ∧ (∀ r, M vm r = ObserverTriad.smul (-Real.sqrt 2) vm r)
    ∧ (∀ r, S vm r = ObserverTriad.smul 1 vm r) :=
  ⟨MS_commute, eig_0, S_eig_v0, eig_p, S_eig_vp, eig_m, S_eig_vm⟩

/-- The matrices commute: `Mmat * Smat = Smat * Mmat`. -/
theorem Mmat_commute_Smat : Commute Mmat Smat := by
  refine Matrix.toLin'.injective (LinearMap.ext fun f => ?_)
  simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_apply]
  rw [Mmat_mulVec, Smat_mulVec, Smat_mulVec, Mmat_mulVec, S_comm_M]

/-- `{v0, vp, vm}` is linearly independent (a basis of `ℝ³`). -/
theorem eigvecs_basis_linearIndependent : LinearIndependent ℝ ![v0, vp, vm] :=
  ObserverTriad.eigvecs_linearIndependent

end TDLean.Spectral.ObserverSpectral
