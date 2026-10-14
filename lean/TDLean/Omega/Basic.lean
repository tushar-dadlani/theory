/-
  TDLean.Omega.Basic -- bilinear algorithms, tensor rank, and its structure (L0-L1).

  NOT a cross-verification file and NOT imported by TDLean.lean.

  The matrix-multiplication exponent ω is defined through the RANK of the matrix
  multiplication tensor ⟨n, m, p⟩: the least number of products in a bilinear algorithm
  computing an n×m by m×p product. This file sets that up over any commutative ring K
  and arbitrary finite index types (so Kronecker products live on product types, with no
  `Fin (n * m)` arithmetic until the very end):

  * `Alg K I J L ι`   -- a bilinear algorithm with terms indexed by ι;
  * `Alg.Valid`       -- the Brent equations, same convention as `Inference.Bilinear`;
  * `rk K I J L`      -- the rank: least `r` with a valid algorithm on `Fin r` terms;
  * structure:        -- reindexing, restriction along injections (monotonicity),
                         change of rings, the schoolbook algorithm (`rk ≤ |I||J||L|`),
                         and the KRONECKER PRODUCT (`rk` is submultiplicative);
  * square formats:   -- `R K n = rk K (Fin n) (Fin n) (Fin n)`, with
                         `R (n * n') ≤ R n * R n'`, monotone, `R (k ^ e) ≤ r ^ e`.
-/
import TDLean.Inference.Bilinear
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Lattice

namespace TDLean.Omega

open Finset Function

/-- A bilinear algorithm for `I×J` times `J×L` over `K`, with one product per term `t : ι`:
    `C a b = Σ_t W t a b · (Σ U t i j · A i j) · (Σ V t j l · B j l)`. -/
structure Alg (K : Type*) (I J L ι : Type*) where
  U : ι → I → J → K
  V : ι → J → L → K
  W : ι → I → L → K

namespace Alg

variable {K K' : Type*} [CommRing K] [CommRing K']
variable {I J L I' J' L' ι ι' : Type*}
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]
variable [DecidableEq I'] [DecidableEq J'] [DecidableEq L']

/-- The Brent equations: the algorithm's tensor IS the matrix multiplication tensor. -/
def Valid [Fintype ι] (A : Alg K I J L ι) : Prop :=
  ∀ i j j' l a b, ∑ t, A.U t i j * A.V t j' l * A.W t a b =
    if j = j' ∧ i = a ∧ l = b then 1 else 0

/-! ### Reindexing the terms -/

/-- Rename the terms along `e : ι ≃ ι'`. -/
def reindex (e : ι ≃ ι') (A : Alg K I J L ι) : Alg K I J L ι' :=
  ⟨fun t => A.U (e.symm t), fun t => A.V (e.symm t), fun t => A.W (e.symm t)⟩

theorem Valid.reindex [Fintype ι] [Fintype ι'] {A : Alg K I J L ι} (h : A.Valid)
    (e : ι ≃ ι') : (A.reindex e).Valid := by
  intro i j j' l a b
  rw [← h i j j' l a b]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

/-! ### Restriction to a smaller format -/

/-- Restrict an algorithm for `(I, J, L)` to `(I', J', L')` along maps into it. -/
def restrict (fI : I' → I) (fJ : J' → J) (fL : L' → L) (A : Alg K I J L ι) :
    Alg K I' J' L' ι :=
  ⟨fun t i j => A.U t (fI i) (fJ j), fun t j l => A.V t (fJ j) (fL l),
   fun t a b => A.W t (fI a) (fL b)⟩

theorem Valid.restrict [Fintype ι] {A : Alg K I J L ι} (h : A.Valid)
    {fI : I' → I} {fJ : J' → J} {fL : L' → L}
    (hI : Injective fI) (hJ : Injective fJ) (hL : Injective fL) :
    (A.restrict fI fJ fL).Valid := by
  intro i j j' l a b
  exact (h (fI i) (fJ j) (fJ j') (fL l) (fI a) (fL b)).trans
    (by simp only [hI.eq_iff, hJ.eq_iff, hL.eq_iff])

/-! ### Change of rings -/

/-- Push the coefficients through a ring hom (e.g. `ℤ → K`). -/
def map (φ : K →+* K') (A : Alg K I J L ι) : Alg K' I J L ι :=
  ⟨fun t i j => φ (A.U t i j), fun t j l => φ (A.V t j l), fun t a b => φ (A.W t a b)⟩

theorem Valid.map [Fintype ι] {A : Alg K I J L ι} (h : A.Valid) (φ : K →+* K') :
    (A.map φ).Valid := by
  intro i j j' l a b
  have hφ : ∑ t, φ (A.U t i j) * φ (A.V t j' l) * φ (A.W t a b)
      = φ (∑ t, A.U t i j * A.V t j' l * A.W t a b) := by simp [map_sum, map_mul]
  change ∑ t, φ (A.U t i j) * φ (A.V t j' l) * φ (A.W t a b) = _
  rw [hφ, h]
  split_ifs <;> simp

/-! ### The Kronecker product -/

/-- Run `A` on the outer indices and `B` on the inner ones: `|ι| · |ι'|` products for the
    format `(I×I', J×J', L×L')`. This is block recursion, stated once. -/
def kron (A : Alg K I J L ι) (B : Alg K I' J' L' ι') :
    Alg K (I × I') (J × J') (L × L') (ι × ι') :=
  ⟨fun t i j => A.U t.1 i.1 j.1 * B.U t.2 i.2 j.2,
   fun t j l => A.V t.1 j.1 l.1 * B.V t.2 j.2 l.2,
   fun t a b => A.W t.1 a.1 b.1 * B.W t.2 a.2 b.2⟩

theorem Valid.kron [Fintype ι] [Fintype ι'] {A : Alg K I J L ι} {B : Alg K I' J' L' ι'}
    (hA : A.Valid) (hB : B.Valid) : (A.kron B).Valid := by
  rintro ⟨i, i'⟩ ⟨j, j'⟩ ⟨k, k'⟩ ⟨l, l'⟩ ⟨a, a'⟩ ⟨b, b'⟩
  simp only [Alg.kron, Fintype.sum_prod_type]
  calc ∑ x, ∑ y, A.U x i j * B.U y i' j' * (A.V x k l * B.V y k' l') *
          (A.W x a b * B.W y a' b')
      = ∑ x, ∑ y, (A.U x i j * A.V x k l * A.W x a b) *
          (B.U y i' j' * B.V y k' l' * B.W y a' b') :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ x, A.U x i j * A.V x k l * A.W x a b) *
          (∑ y, B.U y i' j' * B.V y k' l' * B.W y a' b') := (Finset.sum_mul_sum _ _ _ _).symm
    _ = (if j = k ∧ i = a ∧ l = b then 1 else 0) *
          (if j' = k' ∧ i' = a' ∧ l' = b' then 1 else 0) := by rw [hA, hB]
    _ = _ := by split_ifs <;> simp_all [Prod.mk.injEq]

/-! ### The schoolbook algorithm -/

/-- One product per `(i, j, l)`: `A i j · B j l`, added into `C i l`. -/
def naive (K : Type*) [CommRing K] (I J L : Type*) [DecidableEq I] [DecidableEq J]
    [DecidableEq L] : Alg K I J L (I × J × L) :=
  ⟨fun t i j => if i = t.1 ∧ j = t.2.1 then 1 else 0,
   fun t j l => if j = t.2.1 ∧ l = t.2.2 then 1 else 0,
   fun t a b => if a = t.1 ∧ b = t.2.2 then 1 else 0⟩

theorem naive_valid [Fintype I] [Fintype J] [Fintype L] : (naive K I J L).Valid := by
  intro i j j' l a b
  simp only [naive, Fintype.sum_prod_type, ite_and, mul_ite, mul_zero]
  by_cases h1 : j = j' <;> by_cases h2 : i = a <;> by_cases h3 : l = b <;>
    simp [h1, h2, h3]

end Alg

/-! ## Rank -/

section Rank

-- `rk` is defined for any index types; finiteness is needed only in PROOFS (to exhibit
-- the schoolbook algorithm, so that the rank is attained), not in the statements.
set_option linter.unusedFintypeInType false

variable (K : Type*) [CommRing K]
variable (I J L : Type*) [Fintype I] [Fintype J] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq L]

/-- The rank of the matrix multiplication tensor of format `(I, J, L)` over `K`: the least
    number of products in a valid bilinear algorithm. -/
noncomputable def rk : ℕ :=
  sInf {r : ℕ | ∃ A : Alg K I J L (Fin r), A.Valid}

variable {K I J L}

theorem rk_nonempty : {r : ℕ | ∃ A : Alg K I J L (Fin r), A.Valid}.Nonempty :=
  ⟨_, _, (Alg.naive_valid (K := K) (I := I) (J := J) (L := L)).reindex
    (Fintype.equivFin _)⟩

omit [Fintype I] [Fintype J] [Fintype L] in
/-- Any valid algorithm bounds the rank by its number of terms. -/
theorem rk_le {ι : Type*} [Fintype ι] (A : Alg K I J L ι) (h : A.Valid) :
    rk K I J L ≤ Fintype.card ι :=
  Nat.sInf_le ⟨_, h.reindex (Fintype.equivFin ι)⟩

/-- The rank is attained. -/
theorem exists_valid_rk : ∃ A : Alg K I J L (Fin (rk K I J L)), A.Valid :=
  Nat.sInf_mem rk_nonempty

theorem rk_le_card : rk K I J L ≤ Fintype.card I * Fintype.card J * Fintype.card L := by
  simpa [Fintype.card_prod, mul_assoc] using rk_le _ (Alg.naive_valid (K := K))

/-- Rank is monotone under injections of the three index types. -/
theorem rk_mono {I' J' L' : Type*} [Fintype I'] [Fintype J'] [Fintype L']
    [DecidableEq I'] [DecidableEq J'] [DecidableEq L']
    {fI : I' → I} {fJ : J' → J} {fL : L' → L}
    (hI : Injective fI) (hJ : Injective fJ) (hL : Injective fL) :
    rk K I' J' L' ≤ rk K I J L := by
  obtain ⟨A, hA⟩ := exists_valid_rk (K := K) (I := I) (J := J) (L := L)
  simpa using rk_le _ (hA.restrict hI hJ hL)

/-- **Submultiplicativity**: the Kronecker product of two algorithms. -/
theorem rk_prod_le {I' J' L' : Type*} [Fintype I'] [Fintype J'] [Fintype L']
    [DecidableEq I'] [DecidableEq J'] [DecidableEq L'] :
    rk K (I × I') (J × J') (L × L') ≤ rk K I J L * rk K I' J' L' := by
  obtain ⟨A, hA⟩ := exists_valid_rk (K := K) (I := I) (J := J) (L := L)
  obtain ⟨B, hB⟩ := exists_valid_rk (K := K) (I := I') (J := J') (L := L')
  simpa using rk_le _ (hA.kron hB)

end Rank

/-! ## Square formats -/

section Square

variable (K : Type*) [CommRing K]

/-- `R K n`: the rank of `n×n` matrix multiplication over `K`. -/
noncomputable def R (n : ℕ) : ℕ := rk K (Fin n) (Fin n) (Fin n)

variable {K}

theorem R_le_cube (n : ℕ) : R K n ≤ n ^ 3 := by
  simpa [R, pow_succ, mul_assoc] using rk_le_card (K := K) (I := Fin n) (J := Fin n) (L := Fin n)

theorem R_mono {n n' : ℕ} (h : n ≤ n') : R K n ≤ R K n' :=
  rk_mono (Fin.castLE_injective h) (Fin.castLE_injective h) (Fin.castLE_injective h)

theorem R_mul_le (n n' : ℕ) : R K (n * n') ≤ R K n * R K n' := by
  have e := (finProdFinEquiv (m := n) (n := n')).symm
  calc R K (n * n') ≤ rk K (Fin n × Fin n') (Fin n × Fin n') (Fin n × Fin n') :=
        rk_mono e.injective e.injective e.injective
    _ ≤ R K n * R K n' := rk_prod_le

theorem R_pow_le {k r : ℕ} (h : R K k ≤ r) (e : ℕ) : R K (k ^ e) ≤ r ^ e := by
  induction e with
  | zero =>
    simpa [R] using rk_le_card (K := K) (I := Fin 1) (J := Fin 1) (L := Fin 1)
  | succ e ih =>
    calc R K (k ^ (e + 1)) = R K (k ^ e * k) := by rw [pow_succ]
      _ ≤ R K (k ^ e) * R K k := R_mul_le _ _
      _ ≤ r ^ e * r := Nat.mul_le_mul ih h
      _ = r ^ (e + 1) := (pow_succ r e).symm

/-- A valid integer-coefficient algorithm from the search harness bounds `R` over every
    commutative ring. -/
theorem R_le_of_bilinear {k r : ℕ} (B : Inference.Bilinear k k k r) (h : B.Brent) :
    R K k ≤ r := by
  let A : Alg ℤ (Fin k) (Fin k) (Fin k) (Fin r) := ⟨B.U, B.V, B.W⟩
  have hA : A.Valid := h
  simpa using rk_le _ (hA.map (Int.castRingHom K))

/-- Strassen: `R K 2 ≤ 7` over every commutative ring. -/
theorem R_two_le_seven : R K 2 ≤ 7 :=
  R_le_of_bilinear Inference.Bilinear.strassen Inference.Bilinear.strassen_brent

end Square

end TDLean.Omega
