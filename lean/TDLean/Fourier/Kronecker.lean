/-
  TDLean.Fourier.Kronecker -- applying a Kronecker chain without forming it.

  NOT a cross-verification file and NOT imported by TDLean.lean.

  A Kronecker structure is a binary tree whose leaves are small square matrices and whose
  nodes are Kronecker products: it describes A₁ ⊗ A₂ ⊗ … ⊗ A_N acting on functions on
  X₁ × X₂ × … × X_N. Forming the product and multiplying costs |X|² multiplications.
  `fast` never forms it: at a node A ⊗ B it applies A along every slice, then B along
  every slice. Value and cost are produced by the same program (`Inference.Costed`); a
  leaf is a schoolbook matrix-vector product, n² multiplications.

  * `fast_val`  -- `fast` computes exactly (⊗ A_i) · v;
  * `fast_cost` -- it costs |X| · Σᵢ |Xᵢ| multiplications (vs |X|² = |X| · Πᵢ |Xᵢ|);
  * `leafSum_le_size` -- when every factor has size ≥ 2, Σ ≤ Π, so `fast` is never worse.

  Group instances. For an abelian product group G = G₁ × … × G_N the Fourier transform is
  the Kronecker product of the factors' transforms (characters of a product are products
  of characters), so this IS the fast transform for product groups:
  * `walsh`: the Walsh–Hadamard transform, the Fourier transform of (ℤ/2)^N: cost
    N · 2^(N+1) instead of 4^N (`walsh_cost`);
  * `dftProd`: DFT leaves ζᵢ^(j k); the product's matrix entry is Πᵢ ζᵢ^(jᵢ kᵢ), the
    character table of ℤ/n₁ × ℤ/n₂ × … (`dftProd_mat_apply`).
  Not covered: Cooley–Tukey for a single cyclic group ℤ/2^N (needs twiddle factors), the
  Good–Thomas CRT reindexing ℤ/nm ≅ ℤ/n × ℤ/m, and non-abelian groups.
-/
import TDLean.Inference.Cost
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Prod

namespace TDLean.Fourier

open Finset Inference Matrix
open scoped Kronecker

variable {K : Type} [CommRing K]

/-- A Kronecker chain (as a tree): leaves are n×n matrices, nodes are ⊗. -/
inductive KStruct (K : Type) : Type
  | leaf (n : ℕ) (F : Matrix (Fin n) (Fin n) K)
  | prod (A B : KStruct K)

namespace KStruct

/-- The index type: Fin n at a leaf, the product at a node. -/
def idx : KStruct K → Type
  | leaf n _ => Fin n
  | prod A B => idx A × idx B

instance instFintype : (T : KStruct K) → Fintype (idx T)
  | leaf n _ => inferInstanceAs (Fintype (Fin n))
  | prod A B => @instFintypeProd _ _ (instFintype A) (instFintype B)

instance instDecEq : (T : KStruct K) → DecidableEq (idx T)
  | leaf n _ => inferInstanceAs (DecidableEq (Fin n))
  | prod A B => @instDecidableEqProd _ _ (instDecEq A) (instDecEq B)

/-- The full matrix the chain describes. -/
def mat : (T : KStruct K) → Matrix (idx T) (idx T) K
  | leaf _ F => F
  | prod A B => mat A ⊗ₖ mat B

/-- |X| and Σ of the leaf sizes. -/
def size (T : KStruct K) : ℕ := Fintype.card (idx T)

def leafSum : KStruct K → ℕ
  | leaf n _ => n
  | prod A B => leafSum A + leafSum B

omit [CommRing K] in
theorem size_leaf (n : ℕ) (F : Matrix (Fin n) (Fin n) K) : size (leaf n F) = n :=
  Fintype.card_fin n

omit [CommRing K] in
theorem size_prod (A B : KStruct K) : size (prod A B) = size A * size B :=
  Fintype.card_prod _ _

end KStruct

open KStruct

/-- Run a costed computation for every element of a finite type; costs add. -/
def forEach {β γ : Type} [Fintype β] (f : β → Costed γ) : Costed (β → γ) :=
  ⟨fun b => (f b).val, ∑ b, (f b).cost⟩

/-- **The fast algorithm.** At A ⊗ B: apply A along each B-slice, then B along each
    A-slice. At a leaf: a schoolbook matrix-vector product (n² multiplications). -/
def fast : (T : KStruct K) → (idx T → K) → Costed (idx T → K)
  | leaf n F, v => ⟨F *ᵥ v, n * n⟩
  | prod A B, v =>
    let w := forEach fun b : idx B => fast A fun a => v (a, b)
    let u := forEach fun a : idx A => fast B fun b => w.val b a
    ⟨fun p => u.val p.1 p.2, w.cost + u.cost⟩

/-- **Correctness:** the fast algorithm computes `(⊗ Aᵢ) · v`. -/
theorem fast_val (T : KStruct K) (v : idx T → K) : (fast T v).val = mat T *ᵥ v := by
  induction T with
  | leaf n F => rfl
  | prod A B ihA ihB =>
    funext p
    have hs : ∀ f : idx A × idx B → K, (∑ x : idx (prod A B), f x) = ∑ a, ∑ b, f (a, b) :=
      fun f => Fintype.sum_prod_type f
    simp only [fast, forEach, ihA, ihB, mat]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    rw [hs]
    simp only [kroneckerMap_apply]
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Cost:** |X| · Σᵢ |Xᵢ| multiplications, independent of the input. -/
theorem fast_cost (T : KStruct K) (v : idx T → K) :
    (fast T v).cost = size T * leafSum T := by
  induction T with
  | leaf n F => simp [fast, size_leaf, leafSum]
  | prod A B ihA ihB =>
    simp only [fast, forEach, ihA, ihB, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      size_prod, leafSum]
    simp only [size]
    ring

/-- Applying the full matrix directly costs |X|² multiplications. -/
def directCost (T : KStruct K) : ℕ := size T * size T

/-- If every factor has size ≥ 2 then Σ ≤ Π, so the fast algorithm is never worse. -/
def AllBig : KStruct K → Prop
  | leaf n _ => 2 ≤ n
  | prod A B => AllBig A ∧ AllBig B

omit [CommRing K] in
theorem leafSum_le_size : (T : KStruct K) → AllBig T → leafSum T ≤ size T ∧ 2 ≤ size T
  | leaf n F, h => by simp only [leafSum, size_leaf]; exact ⟨le_rfl, h⟩
  | prod A B, ⟨hA, hB⟩ => by
    obtain ⟨a1, a2⟩ := leafSum_le_size A hA
    obtain ⟨b1, b2⟩ := leafSum_le_size B hB
    simp only [leafSum, size_prod]
    constructor <;> nlinarith

theorem fast_le_direct (T : KStruct K) (hT : AllBig T) (v : idx T → K) :
    (fast T v).cost ≤ directCost T := by
  rw [fast_cost, directCost]
  exact Nat.mul_le_mul_left _ (leafSum_le_size T hT).1

/-! ## Group instances -/

/-- The 2×2 Hadamard matrix: the Fourier transform of ℤ/2. -/
def had2 : Matrix (Fin 2) (Fin 2) K := !![1, 1; 1, -1]

/-- The Walsh–Hadamard transform of (ℤ/2)^(N+1): N+1 Hadamard factors. -/
def walsh : ℕ → KStruct K
  | 0 => leaf 2 had2
  | N + 1 => prod (leaf 2 had2) (walsh N)

theorem walsh_size (N : ℕ) : size (walsh (K := K) N) = 2 ^ (N + 1) := by
  induction N with
  | zero => simp [walsh, size_leaf]
  | succ N ih => rw [walsh, size_prod, size_leaf, ih]; ring

theorem walsh_leafSum (N : ℕ) : leafSum (walsh (K := K) N) = 2 * (N + 1) := by
  induction N with
  | zero => simp [walsh, leafSum]
  | succ N ih => rw [walsh, leafSum, ih]; simp [leafSum]; ring

/-- **Walsh–Hadamard on (ℤ/2)^(N+1):** (N+1)·2^(N+2) multiplications instead of 4^(N+1). -/
theorem walsh_cost (N : ℕ) (v : idx (walsh (K := K) N) → K) :
    (fast (walsh N) v).cost = (N + 1) * 2 ^ (N + 2) ∧
      directCost (walsh (K := K) N) = 4 ^ (N + 1) := by
  constructor
  · rw [fast_cost, walsh_size, walsh_leafSum]; ring
  · rw [directCost, walsh_size, ← mul_pow]; norm_num

/-- The DFT of ℤ/n with a chosen n-th root of unity ζ: entries ζ^(j·k). -/
def dft (n : ℕ) (ζ : K) : Matrix (Fin n) (Fin n) K := fun j k => ζ ^ ((j : ℕ) * k)

/-- Two cyclic factors: the transform of ℤ/n₁ × ℤ/n₂. -/
def dftProd (n₁ n₂ : ℕ) (ζ₁ ζ₂ : K) : KStruct K := prod (leaf n₁ (dft n₁ ζ₁)) (leaf n₂ (dft n₂ ζ₂))

/-- Its matrix is the character table of ℤ/n₁ × ℤ/n₂: χ_(j₁,j₂)(k₁,k₂) = ζ₁^(j₁k₁)·ζ₂^(j₂k₂). -/
theorem dftProd_mat_apply (n₁ n₂ : ℕ) (ζ₁ ζ₂ : K) (j k : Fin n₁ × Fin n₂) :
    mat (dftProd n₁ n₂ ζ₁ ζ₂) j k = ζ₁ ^ ((j.1 : ℕ) * k.1) * ζ₂ ^ ((j.2 : ℕ) * k.2) := rfl

/-- And the fast algorithm applies it with n₁·n₂·(n₁ + n₂) multiplications, not (n₁n₂)². -/
theorem dftProd_cost (n₁ n₂ : ℕ) (ζ₁ ζ₂ : K) (v : idx (dftProd n₁ n₂ ζ₁ ζ₂) → K) :
    (fast (dftProd n₁ n₂ ζ₁ ζ₂) v).cost = n₁ * n₂ * (n₁ + n₂) := by
  rw [fast_cost]; simp [dftProd, size_prod, size_leaf, leafSum]

end TDLean.Fourier
