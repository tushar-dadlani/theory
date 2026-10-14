/-
  TDLean.Spectral.BerryKeatingM2

  ORACLE: spectral-theory/BerryKeatingM2.v

  What is proved. `2 × 2` complex matrices `M2` (a record of four entries) with entrywise sum,
  matrix product and conjugate transpose form a `BerryKeating.DagAlg` (`M2_DagAlg`). The Pauli
  matrices `X = [[0,1],[1,0]]`, `Z = [[1,0],[0,-1]]` are self-adjoint and do not commute
  (`XZ_ne_ZX`: the `(1,2)` entries are `-1` and `1`), so by `BerryKeating.xp_selfadj_iff_commute`
  the product `X Z` is not self-adjoint (`XZ_not_selfadj`), while `X Z + Z X` is
  (`symmetrised_selfadj`; in fact `X Z + Z X = 0`, `XZ_add_ZX`).

  mathlib identification. `toMatrix : M2 ≃ Matrix (Fin 2) (Fin 2) ℂ` (`!![a, b; c, d]`)
  carries `M2add`, `M2mul`, `M2dag` to `+`, `*`, `conjTranspose` (`toMatrix_add`,
  `toMatrix_mul`, `toMatrix_dag`), so `SelfAdj M2_DagAlg A ↔ (toMatrix A).IsHermitian`
  (`selfAdj_iff_isHermitian`); `X`, `Z` go to the Pauli matrices σₓ, σ_z.
  The record `C` of the Rocq file is `ℂ` here (`ComplexField.toComplex : C ≃+* ℂ`).

  Findings. All statements true as stated. This is a finite-dimensional algebraic example
  of the "why symmetrise" remark in `BerryKeating.v`; it involves no operator `xp` on a
  function space, no spectrum and nothing about ζ. (Wave 2's `BerryKeating.lean` already
  gave a different `2 × 2` example, `matrix_xp_not_hermitian`.)
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.BerryKeating
import Mathlib.LinearAlgebra.Matrix.Hermitian

namespace TDLean.Spectral.BerryKeatingM2

open BerryKeating ComplexConjugate

/-- Transcription of the Rocq record `M2` (entries in `ℂ`). -/
@[ext]
structure M2 where
  m11 : ℂ
  m12 : ℂ
  m21 : ℂ
  m22 : ℂ

/-- Transcription of `M2add`. -/
def M2add (A B : M2) : M2 := ⟨A.m11 + B.m11, A.m12 + B.m12, A.m21 + B.m21, A.m22 + B.m22⟩

/-- Transcription of `M2mul`. -/
def M2mul (A B : M2) : M2 :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21, A.m11 * B.m12 + A.m12 * B.m22,
   A.m21 * B.m11 + A.m22 * B.m21, A.m21 * B.m12 + A.m22 * B.m22⟩

/-- Transcription of `M2dag` (conjugate transpose). -/
def M2dag (A : M2) : M2 := ⟨conj A.m11, conj A.m21, conj A.m12, conj A.m22⟩

/-- ORACLE: spectral-theory/BerryKeatingM2.v : M2add_comm. -/
theorem M2add_comm (A B : M2) : M2add A B = M2add B A := by
  ext <;> simp [M2add, add_comm]

/-- ORACLE: spectral-theory/BerryKeatingM2.v : M2dag_add. -/
theorem M2dag_add (A B : M2) : M2dag (M2add A B) = M2add (M2dag A) (M2dag B) := by
  ext <;> simp [M2add, M2dag]

/-- ORACLE: spectral-theory/BerryKeatingM2.v : M2dag_comp. -/
theorem M2dag_comp (A B : M2) : M2dag (M2mul A B) = M2mul (M2dag B) (M2dag A) := by
  ext <;> simp [M2mul, M2dag] <;> ring

/-- ORACLE: spectral-theory/BerryKeatingM2.v : M2dag_invol. -/
theorem M2dag_invol (A : M2) : M2dag (M2dag A) = A := by
  ext <;> simp [M2dag]

/-- Transcription of `M2_DagAlg`. -/
def M2_DagAlg : DagAlg where
  Op := M2
  Oadd := M2add
  Ocomp := M2mul
  Odag := M2dag
  Oadd_comm := M2add_comm
  Odag_add := M2dag_add
  Odag_comp := M2dag_comp
  Odag_invol := M2dag_invol

/-- Pauli `X`. -/
def X : M2 := ⟨0, 1, 1, 0⟩

/-- Pauli `Z`. -/
def Z : M2 := ⟨1, 0, 0, -1⟩

/-- ORACLE: spectral-theory/BerryKeatingM2.v : X_selfadj. -/
theorem X_selfadj : SelfAdj M2_DagAlg X := by
  change M2dag X = X
  ext <;> simp [M2dag, X]

/-- ORACLE: spectral-theory/BerryKeatingM2.v : Z_selfadj. -/
theorem Z_selfadj : SelfAdj M2_DagAlg Z := by
  change M2dag Z = Z
  ext <;> simp [M2dag, Z]

/-- ORACLE: spectral-theory/BerryKeatingM2.v : XZ_ne_ZX. -/
theorem XZ_ne_ZX : M2mul X Z ≠ M2mul Z X := by
  intro h
  have := congrArg M2.m12 h
  simp [M2mul, X, Z] at this
  norm_num at this

/-- ORACLE: spectral-theory/BerryKeatingM2.v : XZ_not_selfadj. -/
theorem XZ_not_selfadj : ¬ SelfAdj M2_DagAlg (M2_DagAlg.Ocomp X Z) := fun h =>
  XZ_ne_ZX ((xp_selfadj_iff_commute M2_DagAlg X Z X_selfadj Z_selfadj).1 h)

/-- ORACLE: spectral-theory/BerryKeatingM2.v : symmetrised_selfadj. -/
theorem symmetrised_selfadj :
    SelfAdj M2_DagAlg (M2_DagAlg.Oadd (M2_DagAlg.Ocomp X Z) (M2_DagAlg.Ocomp Z X)) :=
  anticomm_selfadj M2_DagAlg X Z X_selfadj Z_selfadj

/-- The anticommutator of the two Pauli matrices is `0` (so its self-adjointness is
immediate). -/
theorem XZ_add_ZX : M2add (M2mul X Z) (M2mul Z X) = ⟨0, 0, 0, 0⟩ := by
  ext <;> simp [M2add, M2mul, X, Z]

/-! ## mathlib: `M2` is `Matrix (Fin 2) (Fin 2) ℂ` -/

/-- `M2 ≃ Matrix (Fin 2) (Fin 2) ℂ`. -/
def toMatrix : M2 ≃ Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := !![A.m11, A.m12; A.m21, A.m22]
  invFun M := ⟨M 0 0, M 0 1, M 1 0, M 1 1⟩
  left_inv A := by ext <;> simp
  right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toMatrix_add (A B : M2) : toMatrix (M2add A B) = toMatrix A + toMatrix B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix, M2add]

theorem toMatrix_mul (A B : M2) : toMatrix (M2mul A B) = toMatrix A * toMatrix B := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix, M2mul, Matrix.mul_apply]

theorem toMatrix_dag (A : M2) : toMatrix (M2dag A) = (toMatrix A).conjTranspose := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toMatrix, M2dag]

/-- Self-adjointness in `M2_DagAlg` is Hermitian-ness of the matrix. -/
theorem selfAdj_iff_isHermitian (A : M2) :
    SelfAdj M2_DagAlg A ↔ (toMatrix A).IsHermitian := by
  change M2dag A = A ↔ _
  rw [Matrix.IsHermitian, ← toMatrix_dag, toMatrix.injective.eq_iff]

theorem toMatrix_X : toMatrix X = !![0, 1; 1, 0] := rfl

theorem toMatrix_Z : toMatrix Z = !![1, 0; 0, -1] := rfl

/-- `XZ_not_selfadj` in mathlib's vocabulary: σₓ σ_z is not Hermitian. -/
theorem pauli_mul_not_isHermitian :
    ¬ ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1]).IsHermitian := by
  rw [← toMatrix_X, ← toMatrix_Z, ← toMatrix_mul, ← selfAdj_iff_isHermitian]
  exact XZ_not_selfadj

end TDLean.Spectral.BerryKeatingM2
