/-
  TDLean.Inference.Bilinear -- the trusted core of a matrix-multiplication search harness.

  NOT a cross-verification file and NOT imported by TDLean.lean. Compile it alone.

  The object a fast matmul algorithm really is: a BILINEAR ALGORITHM of rank `r` for
  `n×m` times `m×p` -- `r` products, each of an integer combination of entries of `A`
  with an integer combination of entries of `B`, recombined linearly into `C`.

  Correctness is a finite system of integer equations (the Brent equations), so a
  candidate from ANY untrusted search can be checked by `decide`. The one theorem proved
  once, `apply_eq_mul`, says: Brent equations hold ⇒ the algorithm computes `A * B` over
  EVERY ring, commutative or not. Non-commutative is the point: matrices of blocks form
  a ring, so the same theorem justifies applying the algorithm recursively to blocks,
  which is where `r` products turns into `O(n ^ log_n r)`.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace TDLean.Inference

open Finset

/-- A bilinear algorithm of rank `r` for `n×m` times `m×p`. -/
structure Bilinear (n m p r : ℕ) where
  U : Fin r → Fin n → Fin m → ℤ
  V : Fin r → Fin m → Fin p → ℤ
  W : Fin r → Fin n → Fin p → ℤ

namespace Bilinear

variable {n m p r : ℕ}

/-- The Brent equations: the algorithm's tensor equals the matmul tensor. -/
def Brent (alg : Bilinear n m p r) : Prop :=
  ∀ i j k l a b, ∑ t, alg.U t i j * alg.V t k l * alg.W t a b =
    if j = k ∧ i = a ∧ l = b then 1 else 0

/-- The executable checker: plain list folds, so the kernel evaluates it directly. -/
def brentB (alg : Bilinear n m p r) : Bool :=
  (List.finRange n).all fun i => (List.finRange m).all fun j =>
  (List.finRange m).all fun k => (List.finRange p).all fun l =>
  (List.finRange n).all fun a => (List.finRange p).all fun b =>
    decide (((List.finRange r).map fun t => alg.U t i j * alg.V t k l * alg.W t a b).sum =
      if j = k ∧ i = a ∧ l = b then 1 else 0)

/-- Soundness, proved once: the checker accepting means the Brent equations hold. -/
theorem brentB_sound (alg : Bilinear n m p r) (h : alg.brentB = true) : alg.Brent := by
  intro i j k l a b
  simp only [brentB, List.all_eq_true, List.mem_finRange, forall_const,
    decide_eq_true_eq] at h
  rw [Fin.sum_univ_def]
  exact h i j k l a b

/-- Run the algorithm over a ring `R`: exactly `r` multiplications in `R`. -/
def apply {R : Type*} [Ring R] (alg : Bilinear n m p r)
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) :
    Matrix (Fin n) (Fin p) R :=
  fun a b => ∑ t, alg.W t a b •
    ((∑ i, ∑ j, alg.U t i j • A i j) * (∑ k, ∑ l, alg.V t k l • B k l))

/-- Brent equations ⇒ the algorithm computes `A * B`, over any ring. -/
theorem apply_eq_mul {R : Type*} [Ring R] (alg : Bilinear n m p r) (h : alg.Brent)
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin p) R) :
    alg.apply A B = A * B := by
  ext a b
  unfold Brent at h
  -- Expanding one product: simp leaves the B-indices (k, l) outermost.
  have expand : ∀ t, alg.W t a b •
      ((∑ i, ∑ j, alg.U t i j • A i j) * (∑ k, ∑ l, alg.V t k l • B k l))
      = ∑ k, ∑ l, ∑ i, ∑ j,
          (alg.U t i j * alg.V t k l * alg.W t a b) • (A i j * B k l) := by
    intro t
    simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_smul_comm,
      smul_smul, mul_comm (alg.W t a b)]
  calc alg.apply A B a b
      = ∑ t, ∑ k, ∑ l, ∑ i, ∑ j,
          (alg.U t i j * alg.V t k l * alg.W t a b) • (A i j * B k l) := by
        simp only [apply, expand]
    _ = ∑ k, ∑ l, ∑ i, ∑ j,
          (∑ t, alg.U t i j * alg.V t k l * alg.W t a b) • (A i j * B k l) := by
        simp only [Finset.sum_smul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ k, ∑ l, ∑ i, ∑ j,
          (if j = k ∧ i = a ∧ l = b then (1 : ℤ) else 0) • (A i j * B k l) := by
        simp only [h]
    _ = (A * B) a b := by
        simp [ite_smul, Matrix.mul_apply, ite_and, Finset.sum_ite_eq']

/-! ## Two certificates, checked by the kernel -/

/-- The schoolbook algorithm: rank 8 for 2×2. -/
def naive2 : Bilinear 2 2 2 8 where
  U t i j := if (t.val / 4 = i.val ∧ t.val / 2 % 2 = j.val) then 1 else 0
  V t k l := if (t.val / 2 % 2 = k.val ∧ t.val % 2 = l.val) then 1 else 0
  W t a b := if (t.val / 4 = a.val ∧ t.val % 2 = b.val) then 1 else 0

/-- Strassen (1969): rank 7 for 2×2. -/
def strassen : Bilinear 2 2 2 7 where
  U := ![![![1, 0], ![0, 1]], ![![0, 0], ![1, 1]], ![![1, 0], ![0, 0]], ![![0, 0], ![0, 1]],
         ![![1, 1], ![0, 0]], ![![-1, 0], ![1, 0]], ![![0, 1], ![0, -1]]]
  V := ![![![1, 0], ![0, 1]], ![![1, 0], ![0, 0]], ![![0, 1], ![0, -1]], ![![-1, 0], ![1, 0]],
         ![![0, 0], ![0, 1]], ![![1, 1], ![0, 0]], ![![0, 0], ![1, 1]]]
  W := ![![![1, 0], ![0, 1]], ![![0, 0], ![1, -1]], ![![0, 1], ![0, 1]], ![![1, 0], ![1, 0]],
         ![![-1, 1], ![0, 0]], ![![0, 0], ![0, 1]], ![![1, 0], ![0, 0]]]

theorem naive2_brent : naive2.Brent := brentB_sound _ (by decide +kernel)

theorem strassen_brent : strassen.Brent := brentB_sound _ (by decide +kernel)

/-- Strassen is correct over every ring -- including rings of matrix blocks. -/
theorem strassen_correct {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) R) : strassen.apply A B = A * B :=
  apply_eq_mul strassen strassen_brent A B

/-- One level of block recursion, for free: blocks of size `k` form a ring. -/
theorem strassen_blocks (k : ℕ) {R : Type*} [Ring R]
    (A B : Matrix (Fin 2) (Fin 2) (Matrix (Fin k) (Fin k) R)) :
    strassen.apply A B = A * B :=
  strassen_correct A B

end Bilinear

end TDLean.Inference
