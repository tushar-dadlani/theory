/-
  TDLean.Spectral.HopfGroupAlgebra

  ORACLE: spectral-theory/HopfGroupAlgebra.v

  WHAT IS PROVED. Fix `n > 0` (Rocq section hypothesis `Hn`, here `[NeZero n]`). Elements of
  `k[ℤ/nℤ]` are represented as `ℕ → ℤ`, read on the representatives `0 ≤ k < n`:
  * convolution `gconv a b k = Σ_{i,j<n} [(i+j) mod n = k] a i b j`, unit `gunit = δ_0`,
    inversion `ginv a k = a ((n-k) mod n)`, pairing `dot a φ = Σ_{k<n} a k φ k`;
  * duality: `⟨a ⋆ b, φ⟩ = Σ a_i b_j φ((i+j) mod n)`, `⟨a, φψ⟩ = Σ a φ ψ`, `⟨δ_0, φ⟩ = φ 0`,
    `⟨a, 1⟩ = Σ a`;
  * antipode identity `SidDelta a k = [k = 0] · Σ a` (and `= gunit k · Σ a`);
  * convolution is commutative and bilinear (all `k`), unital, associative, and `ginv` is
    involutive (on representatives `k < n`, as in Rocq).

  IDENTIFICATIONS WITH MATHLIB.
  * `toAMA n a : AddMonoidAlgebra ℤ (ZMod n)`, `toAMA n a z = a z.val`, sends convolution to
    multiplication (`toAMA_gconv`), `gunit` to `1` (`toAMA_gunit`), and is a bijection between
    functions on representatives and the group algebra (`toAMA_eq_iff`). Hence `gconv_assoc`,
    `gconv_unit_r` are images of the ring axioms of `ℤ[ℤ/nℤ]`.
  * The augmentation is the coalgebra counit (`counit_toAMA`), `ginv` is mathlib's Hopf
    antipode `HopfAlgebra.antipode ℤ` on `AddMonoidAlgebra ℤ (ZMod n)` (`antipode_toAMA`,
    via `ZMod.neg_val'`), and `SidDelta` is `m ∘ (S ⊗ id) ∘ Δ`
    (`mulAntipodeComul_toAMA`). The general finite-abelian-group version is
    `TDLean.Spectral.HopfGroupAlgebraGen`.

  FINDINGS. All results are true and faithfully stated. The Rocq "list toolkit" lemmas
  (`sumf_*` over `list nat` with `NoDup`) are transcribed over `Finset ℕ` (a `Finset` is a
  duplicate-free list up to order). As in `HopfGroupAlgebraGen`, the coproduct is never
  defined in Rocq; the duality theorems describe it, mathlib's coalgebra structure supplies
  it. `counit_unit_pairing` is the only result that genuinely needs `n > 0`; elsewhere the
  hypothesis is either unused or only enters through `k < n`.
-/
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Fintype

namespace TDLean.Spectral.HopfGroupAlgebra

open Finset

set_option linter.unusedSectionVars false

section GroupAlgebra

variable (n : ℕ) [NeZero n]

/-! ## The finite-sum toolkit -/

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : sumf_ext (over a `Finset ℕ`). -/
theorem sumf_ext (l : Finset ℕ) (f g : ℕ → ℤ) (h : ∀ k ∈ l, f k = g k) :
    ∑ k ∈ l, f k = ∑ k ∈ l, g k := Finset.sum_congr rfl h

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : sumf_zero. -/
theorem sumf_zero (l : Finset ℕ) : ∑ _k ∈ l, (0 : ℤ) = 0 := Finset.sum_const_zero

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : sumf_add. -/
theorem sumf_add (l : Finset ℕ) (f g : ℕ → ℤ) :
    ∑ k ∈ l, (f k + g k) = ∑ k ∈ l, f k + ∑ k ∈ l, g k := Finset.sum_add_distrib

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : sumf_scal. -/
theorem sumf_scal (l : Finset ℕ) (c : ℤ) (f : ℕ → ℤ) :
    ∑ k ∈ l, c * f k = c * ∑ k ∈ l, f k := (Finset.mul_sum ..).symm

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : sumf_swap. -/
theorem sumf_swap (l1 l2 : Finset ℕ) (F : ℕ → ℕ → ℤ) :
    ∑ i ∈ l1, ∑ j ∈ l2, F i j = ∑ j ∈ l2, ∑ i ∈ l1, F i j := Finset.sum_comm

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : sumf_sift. -/
theorem sumf_sift (l : Finset ℕ) (m : ℕ) (g : ℕ → ℤ) (hm : m ∈ l) :
    ∑ k ∈ l, (if m = k then g k else 0) = g m := by
  rw [Finset.sum_ite_eq]; simp [hm]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : sumf_single. -/
theorem sumf_single (l : Finset ℕ) (m : ℕ) (h : ℕ → ℤ) (hm : m ∈ l)
    (hz : ∀ j ∈ l, j ≠ m → h j = 0) : ∑ k ∈ l, h k = h m :=
  Finset.sum_eq_single_of_mem m hm hz

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : bigsum. -/
def bigsum (f : ℕ → ℤ) : ℤ := ∑ k ∈ range n, f k

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : bigsum_mul_r. -/
theorem bigsum_mul_r (f : ℕ → ℤ) (c : ℤ) : bigsum n f * c = bigsum n fun k => f k * c :=
  Finset.sum_mul ..

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : bigsum_swap. -/
theorem bigsum_swap (F : ℕ → ℕ → ℤ) :
    (bigsum n fun i => bigsum n fun j => F i j) = bigsum n fun j => bigsum n fun i => F i j :=
  Finset.sum_comm

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : dsum. -/
def dsum (F : ℕ → ℕ → ℤ) : ℤ := bigsum n fun i => bigsum n fun j => F i j

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : dsum_mul_r. -/
theorem dsum_mul_r (F : ℕ → ℕ → ℤ) (c : ℤ) :
    dsum n F * c = dsum n fun i j => F i j * c := by
  simp only [dsum, bigsum, Finset.sum_mul]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : bigsum_dsum_swap. -/
theorem bigsum_dsum_swap (F : ℕ → ℕ → ℕ → ℤ) :
    (bigsum n fun k => dsum n fun i j => F k i j) =
      dsum n fun i j => bigsum n fun k => F k i j := by
  simp only [dsum, bigsum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : dsum_swap. -/
theorem dsum_swap (F : ℕ → ℕ → ℤ) : dsum n F = dsum n fun i j => F j i := by
  simp only [dsum, bigsum]; exact Finset.sum_comm

/-! ## The group algebra -/

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : gunit. -/
def gunit : ℕ → ℤ := fun k => if k = 0 then 1 else 0

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : gconv. -/
def gconv (a b : ℕ → ℤ) : ℕ → ℤ :=
  fun k => dsum n fun i j => if (i + j) % n = k then a i * b j else 0

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : ginv. -/
def ginv (a : ℕ → ℤ) : ℕ → ℤ := fun k => a ((n - k) % n)

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : dot. -/
def dot (a φ : ℕ → ℤ) : ℤ := bigsum n fun k => a k * φ k

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : product_coproduct_duality. -/
theorem product_coproduct_duality (a b φ : ℕ → ℤ) :
    dot n (gconv n a b) φ = dsum n fun i j => a i * b j * φ ((i + j) % n) := by
  simp only [dot, gconv, dsum, bigsum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Nat.mod_lt _ (Nat.pos_of_neZero n)]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : coproduct_product_duality. -/
theorem coproduct_product_duality (a φ ψ : ℕ → ℤ) :
    dot n a (fun k => φ k * ψ k) = bigsum n fun g => a g * φ g * ψ g := by
  simp only [dot, bigsum, mul_assoc]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : counit_unit_pairing. -/
theorem counit_unit_pairing (φ : ℕ → ℤ) : dot n (gunit) φ = φ 0 := by
  simp only [dot, bigsum, gunit, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp [Nat.pos_of_neZero n]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : counit_augmentation. -/
theorem counit_augmentation (a : ℕ → ℤ) : dot n a (fun _ => 1) = bigsum n a := by
  simp [dot]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : SidDelta (`m ∘ (S ⊗ id) ∘ Δ`). -/
def SidDelta (a : ℕ → ℤ) : ℕ → ℤ :=
  fun k => bigsum n fun g => if ((n - g) % n + g) % n = k then a g else 0

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : neg_add_zero. -/
theorem neg_add_zero (g : ℕ) (hg : g < n) : ((n - g) % n + g) % n = 0 := by
  rw [Nat.mod_add_mod, Nat.sub_add_cancel hg.le, Nat.mod_self]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : antipode_axiom. -/
theorem antipode_axiom (a : ℕ → ℤ) (k : ℕ) :
    SidDelta n a k = if k = 0 then bigsum n a else 0 := by
  simp only [SidDelta, bigsum]
  rw [Finset.sum_congr rfl fun g hg => by rw [neg_add_zero n g (Finset.mem_range.1 hg)]]
  rcases eq_or_ne k 0 with rfl | h
  · simp
  · simp [Ne.symm h, h]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : antipode_is_eps_unit. -/
theorem antipode_is_eps_unit (a : ℕ → ℤ) (k : ℕ) :
    SidDelta n a k = gunit k * bigsum n a := by
  rw [antipode_axiom]; simp only [gunit]; split_ifs <;> simp

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : delta. -/
def delta (k : ℕ) : ℕ → ℤ := fun j => if k = j then 1 else 0

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : dot_delta. -/
theorem dot_delta (x : ℕ → ℤ) (k : ℕ) (hk : k < n) : dot n x (delta k) = x k := by
  simp [dot, bigsum, delta, hk]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : gconv_comm. -/
theorem gconv_comm (a b : ℕ → ℤ) (k : ℕ) : gconv n a b k = gconv n b a k := by
  simp only [gconv]
  rw [dsum_swap]
  simp only [dsum, bigsum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm j i, mul_comm (a j)]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : gconv_distrib_l. -/
theorem gconv_distrib_l (a b c : ℕ → ℤ) (k : ℕ) :
    gconv n a (fun j => b j + c j) k = gconv n a b k + gconv n a c k := by
  simp only [gconv, dsum, bigsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : gconv_distrib_r. -/
theorem gconv_distrib_r (a b c : ℕ → ℤ) (k : ℕ) :
    gconv n (fun i => a i + b i) c k = gconv n a c k + gconv n b c k := by
  simp only [gconv, dsum, bigsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

/-! ## Identification with `AddMonoidAlgebra ℤ (ZMod n)` -/

/-- Read a function on representatives as an element of the group algebra `ℤ[ℤ/nℤ]`. -/
noncomputable def toAMA (a : ℕ → ℤ) : AddMonoidAlgebra ℤ (ZMod n) :=
  Finsupp.equivFunOnFinite.symm fun z => a z.val

@[simp] theorem toAMA_apply (a : ℕ → ℤ) (z : ZMod n) : toAMA n a z = a z.val := rfl

theorem toAMA_apply_natCast (a : ℕ → ℤ) (k : ℕ) (hk : k < n) :
    toAMA n a (k : ZMod n) = a k := by
  rw [toAMA_apply, ZMod.val_cast_of_lt hk]

/-- Two functions have the same image iff they agree on representatives. -/
theorem toAMA_eq_iff (a b : ℕ → ℤ) : toAMA n a = toAMA n b ↔ ∀ k < n, a k = b k := by
  constructor
  · intro h k hk
    rw [← toAMA_apply_natCast n a k hk, ← toAMA_apply_natCast n b k hk, h]
  · intro h; ext z; exact h _ (ZMod.val_lt z)

theorem toAMA_eq_sum (a : ℕ → ℤ) :
    toAMA n a = ∑ z : ZMod n, AddMonoidAlgebra.single z (a z.val) :=
  Finsupp.equivFunOnFinite_symm_eq_sum _

/-- Sums over `range n` are sums over `ZMod n`. -/
theorem sum_range_eq_sum_zmod (f : ℕ → ℤ) :
    ∑ i ∈ range n, f i = ∑ z : ZMod n, f z.val := by
  refine Finset.sum_nbij' (fun i => (i : ZMod n)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro z _; simpa using ZMod.val_lt z
  · intro i hi; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hi)
  · intro z _; exact ZMod.natCast_zmod_val z
  · intro i hi; rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hi)]

/-- Convolution is the product of `ℤ[ℤ/nℤ]`. -/
theorem toAMA_gconv (a b : ℕ → ℤ) : toAMA n (gconv n a b) = toAMA n a * toAMA n b := by
  ext z
  rw [AddMonoidAlgebra.mul_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [toAMA_apply, gconv, dsum, bigsum]
  rw [sum_range_eq_sum_zmod]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum_fintype _ _ (by simp), sum_range_eq_sum_zmod]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (x.val + y.val) % n = z.val ↔ x + y = z := by
    rw [← ZMod.val_add]; exact (ZMod.val_injective n).eq_iff
  simp only [toAMA_apply, this]

theorem toAMA_gunit : toAMA n gunit = 1 := by
  ext z
  simp only [toAMA_apply, gunit, AddMonoidAlgebra.one_def, Finsupp.single_apply]
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, ZMod.val_eq_zero, Ne.symm hz]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : gconv_unit_r. -/
theorem gconv_unit_r (a : ℕ → ℤ) (k : ℕ) (hk : k < n) : gconv n a gunit k = a k := by
  exact (toAMA_eq_iff n (gconv n a gunit) a).1
    (by rw [toAMA_gconv, toAMA_gunit, mul_one]) k hk

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : gconv_unit_l. -/
theorem gconv_unit_l (a : ℕ → ℤ) (k : ℕ) (hk : k < n) : gconv n gunit a k = a k := by
  rw [gconv_comm, gconv_unit_r n a k hk]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : dot_R. -/
theorem dot_R (a b c φ : ℕ → ℤ) :
    dot n (gconv n a (gconv n b c)) φ =
      bigsum n fun i => bigsum n fun j => bigsum n fun m =>
        a i * b j * c m * φ ((i + j + m) % n) := by
  rw [product_coproduct_duality]
  simp only [dsum, bigsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := product_coproduct_duality n b c (fun q => a i * φ ((i + q) % n))
  simp only [dot, dsum, bigsum, Nat.add_mod_mod, ← Nat.add_assoc] at this
  simp only [mul_comm (a i) _, mul_assoc] at this ⊢
  simp only [← Finset.mul_sum] at this ⊢
  simp only [← this]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : dot_L. -/
theorem dot_L (a b c φ : ℕ → ℤ) :
    dot n (gconv n (gconv n a b) c) φ =
      bigsum n fun i => bigsum n fun j => bigsum n fun m =>
        a i * b j * c m * φ ((i + j + m) % n) := by
  have hc : gconv n (gconv n a b) c = gconv n c (gconv n a b) := funext (gconv_comm n _ _)
  rw [hc, dot_R]
  simp only [bigsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [show z + x + y = x + y + z by omega]; ring

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : gconv_assoc. -/
theorem gconv_assoc (a b c : ℕ → ℤ) (k : ℕ) (hk : k < n) :
    gconv n (gconv n a b) c k = gconv n a (gconv n b c) k := by
  rw [← dot_delta n (gconv n (gconv n a b) c) k hk, ← dot_delta n (gconv n a (gconv n b c)) k hk,
    dot_L, dot_R]

/-- `gconv_assoc` as the image of associativity in `ℤ[ℤ/nℤ]`. -/
theorem gconv_assoc_via_mathlib (a b c : ℕ → ℤ) (k : ℕ) (hk : k < n) :
    gconv n (gconv n a b) c k = gconv n a (gconv n b c) k :=
  (toAMA_eq_iff n _ _).1 (by simp only [toAMA_gconv, mul_assoc]) k hk

theorem sub_mod_sub (k : ℕ) (hk : k < n) : (n - (n - k) % n) % n = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  · rw [Nat.mod_eq_of_lt (by omega : n - k < n), Nat.sub_sub_self hk.le, Nat.mod_eq_of_lt hk]

/-- ORACLE: spectral-theory/HopfGroupAlgebra.v : ginv_involutive. -/
theorem ginv_involutive (a : ℕ → ℤ) (k : ℕ) (hk : k < n) : ginv n (ginv n a) k = a k := by
  simp only [ginv]; rw [sub_mod_sub n k hk]

/-- The augmentation is mathlib's coalgebra counit on `ℤ[ℤ/nℤ]`. -/
theorem counit_toAMA (a : ℕ → ℤ) : Coalgebra.counit (R := ℤ) (toAMA n a) = bigsum n a := by
  rw [toAMA_eq_sum, map_sum, bigsum, sum_range_eq_sum_zmod]
  simp [AddMonoidAlgebra.counit_single]

/-- `ginv` is mathlib's Hopf antipode on `ℤ[ℤ/nℤ]` (`ZMod.neg_val'`). -/
theorem antipode_toAMA (a : ℕ → ℤ) :
    HopfAlgebra.antipode ℤ (toAMA n a) = toAMA n (ginv n a) := by
  rw [toAMA_eq_sum, toAMA_eq_sum, map_sum]
  simp only [AddMonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id, LinearMap.id_apply,
    ginv]
  exact Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ (fun z => by
    simp [ZMod.neg_val', sub_mod_sub n _ (ZMod.val_lt z)])

/-- `SidDelta` is the map `m ∘ (S ⊗ id) ∘ Δ` of the Hopf algebra `ℤ[ℤ/nℤ]`. -/
theorem mulAntipodeComul_toAMA (a : ℕ → ℤ) :
    LinearMap.mul' ℤ (AddMonoidAlgebra ℤ (ZMod n))
      ((HopfAlgebra.antipode ℤ).rTensor _ (Coalgebra.comul (toAMA n a))) =
      toAMA n (SidDelta n a) := by
  refine (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℤ) (toAMA n a)).trans ?_
  erw [counit_toAMA]
  ext z
  rw [toAMA_apply, antipode_axiom]
  by_cases hz : z = 0
  · simp [hz, AddMonoidAlgebra.intCast_def]
  · simp [hz, ZMod.val_eq_zero, AddMonoidAlgebra.intCast_def]

end GroupAlgebra

end TDLean.Spectral.HopfGroupAlgebra
