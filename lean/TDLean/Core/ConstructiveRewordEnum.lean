/-
  TDLean.Core.ConstructiveRewordEnum -- the bridge used by the step 2 "explicit-data"
  counterparts (`docs/constructive/README.md`): a statement `Fintype.card X = n`,
  `(Finset.univ.filter p).card = n` or `∑ x, f x = m` over a derived `Fintype` uses choice in
  its *statement*; the counterparts state instead that an explicit duplicate-free list
  enumerates `X` (or `p`). The lemmas below turn such a list back into the mathlib statement.
  They go through mathlib's `Finset` and therefore use `Classical.choice` (guarded as such).
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.unusedDecidableInType false

namespace TDLean.Core.ConstructiveRewordEnum

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A duplicate-free list of `p`'s elements has length `(Finset.univ.filter p).card`. -/
theorem filter_card_of_list (p : X → Prop) [DecidablePred p] {n : ℕ}
    (h : ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l ↔ p x) ∧ l.length = n) :
    (Finset.univ.filter p).card = n := by
  obtain ⟨l, hn, hl, hlen⟩ := h
  have : Finset.univ.filter p = l.toFinset := by
    ext x; simp [hl]
  rw [this, List.toFinset_card_of_nodup hn, hlen]

/-- A duplicate-free list of all of `X` has length `Fintype.card X`. -/
theorem card_of_list {n : ℕ} (h : ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l) ∧ l.length = n) :
    Fintype.card X = n := by
  obtain ⟨l, hn, hl, hlen⟩ := h
  have : (Finset.univ : Finset X) = l.toFinset := by
    ext x; simp [hl]
  rw [← Finset.card_univ, this, List.toFinset_card_of_nodup hn, hlen]

/-- Over a duplicate-free list of all of `X`, the list sum is the `Finset` sum. -/
theorem sum_of_list {M : Type*} [AddCommMonoid M] (f : X → M) {m : M}
    (h : ∃ l : List X, l.Nodup ∧ (∀ x, x ∈ l) ∧ (l.map f).sum = m) :
    ∑ x, f x = m := by
  obtain ⟨l, hn, hl, hs⟩ := h
  have : (Finset.univ : Finset X) = l.toFinset := by
    ext x; simp [hl]
  rw [this, List.sum_toFinset f hn, hs]

end TDLean.Core.ConstructiveRewordEnum
