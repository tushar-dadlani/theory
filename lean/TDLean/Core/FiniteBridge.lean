import TDLean.Core.FiniteRange
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

/-!
# Bridge: the core finite counts are mathlib's `Finset.card`, `Fintype.card` and `∑`

Layer L4 (`docs/ARCHITECTURE.md`): the lemmas below equate the choice-free `card`, `count`,
`sum`, `sumRange`, `countRange`, `countIcc` and `sumIccInt` of `TDLean.Core.FiniteEnum` /
`TDLean.Core.FiniteRange` with their mathlib counterparts on the same data. They go through
mathlib's `Finset`, `Finset.range`, `Finset.Icc` and derived `Fintype` instances and therefore
use `Classical.choice` (guarded as such in `Audit/CoreFiniteBridge.lean`).

* `finset_card_eq_length`, `finset_sum_eq_list_sum`: a `Finset` with the members of a
  duplicate-free list has its length, and sums as the list does;
* `card_eq_fintype_card`, `count_eq_card_filter`, `sum_eq_finset_sum` (any `Fintype` instance);
* `sumRange_eq_sum_range`, `countRange_eq_card_filter_range`, `countIcc_eq_card_filter_Icc`,
  `sumIcc_eq_sum_Icc`, `sumIccInt_eq_sum_Icc`.
-/

namespace TDLean.Core.Finite

open Enumeration

variable {α : Type}

/-- A `Finset` with exactly the members of a duplicate-free list has the list's length. -/
theorem finset_card_eq_length [DecidableEq α] {s : Finset α} {l : List α} (hl : l.Nodup)
    (h : ∀ a, a ∈ s ↔ a ∈ l) : s.card = l.length := by
  have : s = l.toFinset := by ext a; rw [h, List.mem_toFinset]
  rw [this, List.toFinset_card_of_nodup hl]

/-- A sum over a `Finset` with exactly the members of a duplicate-free list is the list sum. -/
theorem finset_sum_eq_list_sum [DecidableEq α] {M : Type} [AddCommMonoid M] {s : Finset α}
    {l : List α} (hl : l.Nodup) (h : ∀ a, a ∈ s ↔ a ∈ l) (f : α → M) :
    ∑ a ∈ s, f a = (l.map f).sum := by
  have : s = l.toFinset := by ext a; rw [h, List.mem_toFinset]
  rw [this, List.sum_toFinset f hl]

/-- `Finset.univ` is the enumeration, as a `Finset`. -/
theorem univ_eq_enumeration [Enumeration α] [Fintype α] :
    (Finset.univ : Finset α) = ⟨(elems (α := α) : Multiset α), Multiset.coe_nodup.2 nodup⟩ :=
  (Finset.eq_univ_of_forall fun a => Multiset.mem_coe.2 (complete a)).symm

/-- **`card` is `Fintype.card`**, for any `Fintype` instance. -/
theorem card_eq_fintype_card [Enumeration α] [Fintype α] : card α = Fintype.card α := by
  rw [Fintype.card, univ_eq_enumeration]; rfl

/-- **`count p` is `(Finset.univ.filter p).card`.** -/
theorem count_eq_card_filter [Enumeration α] [Fintype α] (p : α → Prop) [DecidablePred p] :
    count p = (Finset.univ.filter p).card := by
  rw [univ_eq_enumeration]
  change _ = (Multiset.filter p (elems (α := α) : Multiset α)).card
  rw [Multiset.filter_coe, Multiset.coe_card]
  rfl

/-- `count_eq_card_filter` read backwards, with independent `Decidable` instances on the two
sides (they are subsingletons), so it applies whatever instances the statements elaborated. -/
theorem card_filter_eq_count [Enumeration α] [Fintype α] (p : α → Prop)
    {d₁ d₂ : DecidablePred p} :
    (@Finset.filter α p d₁ Finset.univ).card = @count α _ p d₂ := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  exact (count_eq_card_filter p).symm

/-- **`sum f` is `∑ a, f a`.** -/
theorem sum_eq_finset_sum [Enumeration α] [Fintype α] {M : Type} [AddCommMonoid M]
    (f : α → M) : sum f = ∑ a, f a := by
  rw [Finset.sum_eq_multiset_sum, univ_eq_enumeration]
  change _ = (Multiset.map f (elems (α := α) : Multiset α)).sum
  rw [Multiset.map_coe, Multiset.sum_coe]
  rfl

/-- **`sumRange n f` is `∑ i ∈ Finset.range n, f i`.** -/
theorem sumRange_eq_sum_range {M : Type} [AddCommMonoid M] (n : Nat) (f : Nat → M) :
    sumRange n f = ∑ i ∈ Finset.range n, f i := by
  rw [Finset.sum_eq_multiset_sum]
  change _ = (Multiset.map f (List.range n : Multiset Nat)).sum
  rw [Multiset.map_coe, Multiset.sum_coe]
  rfl

theorem countRange_eq_card_filter_range (n : Nat) (p : Nat → Prop) [DecidablePred p] :
    countRange n p = ((Finset.range n).filter p).card := by
  change _ = (Multiset.filter p (List.range n : Multiset Nat)).card
  rw [Multiset.filter_coe, Multiset.coe_card]
  rfl

theorem countIcc_eq_card_filter_Icc (a b : Nat) (p : Nat → Prop) [DecidablePred p] :
    countIcc a b p = ((Finset.Icc a b).filter p).card := by
  refine (finset_card_eq_length (nodup_filter _ (nodup_Icc a b)) fun i => ?_).symm
  rw [Finset.mem_filter, Finset.mem_Icc, mem_filter_iff', mem_Icc, decide_eq_true_iff]

theorem sumIcc_eq_sum_Icc {M : Type} [AddCommMonoid M] (a b : Nat) (f : Nat → M) :
    sumIcc a b f = ∑ i ∈ Finset.Icc a b, f i :=
  (finset_sum_eq_list_sum (nodup_Icc a b) (fun i => by rw [Finset.mem_Icc, mem_Icc]) f).symm

theorem sumIccInt_eq_sum_Icc {M : Type} [AddCommMonoid M] (a b : Int) (f : Int → M) :
    sumIccInt a b f = ∑ x ∈ Finset.Icc a b, f x :=
  (finset_sum_eq_list_sum (nodup_IccInt a b) (fun x => by rw [Finset.mem_Icc, mem_IccInt]) f).symm

end TDLean.Core.Finite
