/-
  TDLean.Spectral.BerryKeating

  ORACLE: spectral-theory/BerryKeating.v

  What is proved. In a "dagger algebra" (a type with a commutative addition, a product, and
  an involution that is additive and reverses products — no associativity, no units), for
  self-adjoint `x, p`: `(x p)† = p x` (`xp_dag`); `x p` is self-adjoint iff `x p = p x`
  (`xp_selfadj_iff_commute`); `x p + p x` is self-adjoint (`anticomm_selfadj`). For ANY map
  `ω : Op → ℂ` with `ω (a†) = conj (ω a)`, `ω a` is real when `a` is self-adjoint
  (`selfadj_real`), hence `ω (x p + p x)` is real (`BK_reality`).

  mathlib identification. Every star ring (`[NonUnitalNonAssocSemiring R] [StarRing R]`) is
  a `DagAlg` (`DagAlg.ofStarRing`), with `SelfAdj ↔ IsSelfAdjoint` (`selfAdj_ofStarRing_iff`);
  `ℂ` with `conj` is the Coq `C_DagAlg`. Over a star ring `anticomm_selfadj` reads
  `IsSelfAdjoint (x * p + p * x)` (`anticomm_isSelfAdjoint`), and in
  `Matrix (Fin 2) (Fin 2) ℂ` (`conjTranspose`) there are Hermitian `x, p` with `x p` NOT
  Hermitian (`matrix_xp_not_hermitian`) — the non-commutative model the Coq comment
  mentions but does not construct.

  Findings.
  * Nothing here concerns the Riemann zeros, the Berry–Keating Hamiltonian as an operator on
    a Hilbert space, or any spectrum: `ω` is an arbitrary function (no linearity, no
    positivity), and "reality" is the one-line fact `z = conj z → Im z = 0`.
    `BK_reality` is the algebraic identity `(xp + px)† = xp + px` plus that fact.
  * `xp_selfadj_iff_commute` holds as stated; the parenthetical "they do not commute"
    is not a theorem of the file (`C_DagAlg` is commutative, where `x p` is self-adjoint).
  No `Admitted` in the Rocq file.
-/
import TDLean.Spectral.ComplexField
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Complex.Basic

namespace TDLean.Spectral.BerryKeating

open ComplexConjugate

/-- Transcription of the Coq record `DagAlg`. -/
structure DagAlg where
  Op : Type
  Oadd : Op → Op → Op
  Ocomp : Op → Op → Op
  Odag : Op → Op
  Oadd_comm : ∀ a b, Oadd a b = Oadd b a
  Odag_add : ∀ a b, Odag (Oadd a b) = Oadd (Odag a) (Odag b)
  Odag_comp : ∀ a b, Odag (Ocomp a b) = Ocomp (Odag b) (Odag a)
  Odag_invol : ∀ a, Odag (Odag a) = a

/-- Transcription of `SelfAdj`. -/
def SelfAdj (A : DagAlg) (a : A.Op) : Prop := A.Odag a = a

section Reality

variable (A : DagAlg)

/-- ORACLE: spectral-theory/BerryKeating.v : xp_dag. -/
theorem xp_dag (x p : A.Op) (hx : SelfAdj A x) (hp : SelfAdj A p) :
    A.Odag (A.Ocomp x p) = A.Ocomp p x := by
  rw [A.Odag_comp, hx, hp]

/-- ORACLE: spectral-theory/BerryKeating.v : xp_selfadj_iff_commute. -/
theorem xp_selfadj_iff_commute (x p : A.Op) (hx : SelfAdj A x) (hp : SelfAdj A p) :
    SelfAdj A (A.Ocomp x p) ↔ A.Ocomp x p = A.Ocomp p x := by
  unfold SelfAdj; rw [xp_dag A x p hx hp]; exact eq_comm

/-- ORACLE: spectral-theory/BerryKeating.v : anticomm_selfadj. -/
theorem anticomm_selfadj (x p : A.Op) (hx : SelfAdj A x) (hp : SelfAdj A p) :
    SelfAdj A (A.Oadd (A.Ocomp x p) (A.Ocomp p x)) := by
  unfold SelfAdj
  rw [A.Odag_add, xp_dag A x p hx hp, xp_dag A p x hp hx, A.Oadd_comm]

variable (ω : A.Op → ℂ) (ω_dag : ∀ a, ω (A.Odag a) = conj (ω a))
include ω_dag

/-- ORACLE: spectral-theory/BerryKeating.v : selfadj_real.
`ω` is an arbitrary map with `ω (a†) = conj (ω a)`; the content is
`z = conj z → Im z = 0`. -/
theorem selfadj_real (a : A.Op) (ha : SelfAdj A a) : (ω a).im = 0 := by
  have h := ω_dag a
  rw [ha] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- ORACLE: spectral-theory/BerryKeating.v : BK_reality.
Purely algebraic: no operator, spectrum, or zeta zero is involved. -/
theorem BK_reality (x p : A.Op) (hx : SelfAdj A x) (hp : SelfAdj A p) :
    (ω (A.Oadd (A.Ocomp x p) (A.Ocomp p x))).im = 0 :=
  selfadj_real A ω ω_dag _ (anticomm_selfadj A x p hx hp)

end Reality

/-- ORACLE: spectral-theory/BerryKeating.v : Cadd_comm'. -/
theorem Cadd_comm' (a b : ℂ) : a + b = b + a := add_comm a b

/-- ORACLE: spectral-theory/BerryKeating.v : Cmul_comm'. -/
theorem Cmul_comm' (a b : ℂ) : a * b = b * a := mul_comm a b

/-! ## mathlib: every star ring is a dagger algebra -/

/-- A star ring is a `DagAlg` (`Odag = star`). -/
def DagAlg.ofStarRing (R : Type) [NonUnitalNonAssocSemiring R] [StarRing R] : DagAlg where
  Op := R
  Oadd := (· + ·)
  Ocomp := (· * ·)
  Odag := star
  Oadd_comm := add_comm
  Odag_add := star_add
  Odag_comp := star_mul
  Odag_invol := star_star

theorem selfAdj_ofStarRing_iff {R : Type} [NonUnitalNonAssocSemiring R] [StarRing R] (a : R) :
    SelfAdj (DagAlg.ofStarRing R) a ↔ IsSelfAdjoint a := Iff.rfl

/-- The Coq `C_DagAlg`: `ℂ` with conjugation. -/
noncomputable def C_DagAlg : DagAlg := DagAlg.ofStarRing ℂ

/-- `anticomm_selfadj` in mathlib's vocabulary. -/
theorem anticomm_isSelfAdjoint {R : Type} [NonUnitalNonAssocSemiring R] [StarRing R]
    {x p : R} (hx : IsSelfAdjoint x) (hp : IsSelfAdjoint p) : IsSelfAdjoint (x * p + p * x) :=
  anticomm_selfadj (DagAlg.ofStarRing R) x p hx hp

/-- Non-vacuity of the symmetrisation: Hermitian `2 × 2` matrices whose product is not
Hermitian, while the anticommutator is. -/
theorem matrix_xp_not_hermitian :
    ∃ x p : Matrix (Fin 2) (Fin 2) ℂ, x.IsHermitian ∧ p.IsHermitian ∧
      ¬ (x * p).IsHermitian ∧ (x * p + p * x).IsHermitian := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 1, 0], ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two] at this
  · exact anticomm_isSelfAdjoint (R := Matrix (Fin 2) (Fin 2) ℂ)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by ext i j; fin_cases i <;> fin_cases j <;> simp)

end TDLean.Spectral.BerryKeating
