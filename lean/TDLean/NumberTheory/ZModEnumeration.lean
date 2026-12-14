import TDLean.NumberTheory.ZModChoiceFree
import TDLean.Core.FiniteRange

/-!
# A choice-free enumeration of `ZMod p`

mathlib's `ZMod.fintype` uses `Classical.choice` (through `Fin.fintype` and `List.nodup_range`),
so `Fintype.card`, `Finset.univ.filter` and `∑ x : ZMod p, …` carry it in their statements. Here
`ZMod p` (for `[NeZero p]`) gets a core `Enumeration` (`TDLean.Core.FiniteEnum`): the casts of
`0, 1, …, p − 1`. Proofs use `ZModChoiceFree.natCast_eq_natCast_iff'` instead of mathlib's.

* `sum_zmod_eq_sumRange`: a sum over `ZMod p` is the range sum of the casts (no laws needed);
* `count_zmod_eq_countRange`: likewise for counts.
-/

namespace TDLean.NumberTheory.ZModEnumeration

open TDLean.Core.Finite

theorem natCast_inj_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  rw [ZModChoiceFree.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

/-- `ZMod p` enumerated as the casts of `0, …, p − 1`. -/
instance (p : ℕ) [NeZero p] : Enumeration (ZMod p) where
  elems := (List.range p).map fun i : ℕ => (i : ZMod p)
  nodup := nodup_map (fun a ha b hb e =>
    natCast_inj_of_lt (mem_range_iff'.1 ha) (mem_range_iff'.1 hb) e) (nodup_range p)
  complete x := mem_map_iff'.2 ⟨x.val, mem_range_iff'.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

theorem card_zmod (p : ℕ) [NeZero p] : card (ZMod p) = p := by
  unfold card; change ((List.range p).map _).length = p
  rw [List.length_map, List.length_range]

/-- **A sum over `ZMod p` is a range sum** (`BSD.sum_zmod_eq_range`, constructively). -/
theorem sum_zmod_eq_sumRange {M : Type} [Add M] [Zero M] (p : ℕ) [NeZero p]
    (f : ZMod p → M) : sum f = sumRange p fun i => f (i : ZMod p) := by
  unfold sum sumRange
  change (((List.range p).map fun i : ℕ => (i : ZMod p)).map f).sum = _
  rw [List.map_map]
  rfl

theorem count_zmod_eq_countRange (p : ℕ) [NeZero p] (P : ZMod p → Prop) [DecidablePred P] :
    count P = countRange p fun i => P (i : ZMod p) := by
  unfold count countRange
  change (((List.range p).map fun i : ℕ => (i : ZMod p)).filter _).length = _
  rw [List.filter_map, List.length_map]
  rfl

end TDLean.NumberTheory.ZModEnumeration
