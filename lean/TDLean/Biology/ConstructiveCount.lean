import TDLean.Biology.GeneticCode
import TDLean.Biology.BioCategory
import TDLean.Core.FiniteBridge

/-!
# Biology: constructive counterparts of the codon counts and of `isoInvariant` (step 4)

* `GeneticCode.stop_codons`, `middle_rule_count`, `wobble_safe_count` count codons with
  `Finset.univ` over a derived `Fintype` (choice). The counterparts count with the core
  enumeration of `Nucleotide × Nucleotide × Nucleotide`.
* `BioCategory.isoInvariant` compares the cardinalities of `ordPos`, a `Finset.range` filter
  (choice). The counterpart compares `ordCount σ = countRange σ.length (signAt σ · = ordered)`,
  by injective counting on lists (`TDLean.Core.FiniteList.length_le_length_of_injOn`).

Counterparts are within `[propext, Quot.sound]`; the `…_of_constructive` lemmas use choice.
-/

namespace TDLean.Biology.ConstructiveCount

open TDLean.Core.Finite

/-! ## Codon counts -/

section Codons

open TDLean.Biology.GeneticCode

instance : Enumeration Nucleotide :=
  .ofList [.G, .A, .T, .C] (by decide) (fun x => by cases x <;> decide)

attribute [local instance high] TDLean.Core.Finite.decForall

theorem stop_codons_constructive :
    count (fun c : Nucleotide × Nucleotide × Nucleotide =>
      translate c.1 c.2.1 c.2.2 = AminoAcid.Stop) = 3 := by decide

theorem middle_rule_count_constructive :
    count (fun c : Nucleotide × Nucleotide × Nucleotide =>
      codonSign c.1 c.2.1 c.2.2 = middleRule c.2.1) = 58 := by decide

theorem wobble_safe_count_constructive :
    count (fun c : Nucleotide × Nucleotide × Nucleotide =>
      ∀ n : Nucleotide, codonSign c.1 c.2.1 n = codonSign c.1 c.2.1 c.2.2) = 60 := by decide

end Codons

section CodonBridges

open TDLean.Biology.GeneticCode

theorem stop_codons_of_constructive :
    (Finset.univ.filter (fun c : Nucleotide × Nucleotide × Nucleotide =>
      translate c.1 c.2.1 c.2.2 = AminoAcid.Stop)).card = 3 := by
  exact (card_filter_eq_count _).trans stop_codons_constructive

theorem middle_rule_count_of_constructive :
    (Finset.univ.filter (fun c : Nucleotide × Nucleotide × Nucleotide =>
      codonSign c.1 c.2.1 c.2.2 = middleRule c.2.1)).card = 58 := by
  exact (card_filter_eq_count _).trans middle_rule_count_constructive

theorem wobble_safe_count_of_constructive :
    (Finset.univ.filter (fun c : Nucleotide × Nucleotide × Nucleotide =>
      ∀ n : Nucleotide, codonSign c.1 c.2.1 n = codonSign c.1 c.2.1 c.2.2)).card = 60 := by
  exact (card_filter_eq_count _).trans wobble_safe_count_constructive

end CodonBridges

/-! ## The isomorphism invariant -/

section Iso

open TDLean.Biology.BioCategory SignClass

/-- The number of ordered positions, a core range count (cf. `ordPos`). -/
def ordCount (σ : SignVec) : ℕ := countRange σ.length fun i => signAt σ i = ordered

theorem lt_length_of_signAt_ordered : ∀ {σ : SignVec} {i : ℕ}, signAt σ i = ordered →
    i < σ.length
  | [], _, h => absurd h (by decide : ¬ transition = ordered)
  | _ :: _, 0, _ => Nat.succ_pos _
  | _ :: σ, i + 1, h => Nat.succ_lt_succ (lt_length_of_signAt_ordered (σ := σ) h)

/-- `iso_parts`, re-proved without simp. -/
theorem iso_parts' {f g : BioMorphism} (h : compose f g = idBio) (i : ℕ) :
    ∃ j, f i = some j ∧ g j = some i := by
  have := congrFun h i
  unfold compose idBio at this
  cases hfi : f i with
  | none => rw [hfi] at this; cases (this : (none : Option ℕ) = some i)
  | some j => rw [hfi] at this; exact ⟨j, rfl, this⟩

theorem ordCount_le {a b : SignVec} {f g : BioMorphism} (hf : SignPreserving a b f)
    (h : compose f g = idBio) : ordCount a ≤ ordCount b := by
  unfold ordCount countRange
  refine length_le_length_of_injOn (fun i => (f i).getD 0) (nodup_filter _ (nodup_range _))
    (fun i _ i' _ e => ?_) (fun i hi => ?_)
  · obtain ⟨j, hj, hgj⟩ := iso_parts' h i
    obtain ⟨j', hj', hgj'⟩ := iso_parts' h i'
    simp only [hj, hj', Option.getD_some] at e
    subst e
    exact Option.some.inj (hgj.symm.trans hgj')
  · obtain ⟨j, hj, -⟩ := iso_parts' h i
    have hi' := of_decide_eq_true (mem_filter_iff'.1 hi).2
    have hbj : signAt b j = ordered := (hf i j hj) ▸ hi'
    simp only [hj, Option.getD_some]
    exact mem_filter_iff'.2 ⟨mem_range_iff'.2 (lt_length_of_signAt_ordered hbj),
      decide_eq_true hbj⟩

/-- `isoInvariant`, constructively: isomorphic objects have the same number of ordered
  positions. -/
theorem isoInvariant_constructive {a b : SignVec} (h : Iso a b) : ordCount a = ordCount b := by
  obtain ⟨f, g, hf, hg, h1, h2⟩ := h
  exact Nat.le_antisymm (ordCount_le hf h1) (ordCount_le hg h2)

/-- Bridge: `ordPos σ` has `ordCount σ` elements. -/
theorem card_ordPos (σ : SignVec) : (ordPos σ).card = ordCount σ :=
  (countRange_eq_card_filter_range _ _).symm

theorem isoInvariant_of_constructive {a b : SignVec} (h : Iso a b) :
    (ordPos a).card = (ordPos b).card := by
  rw [card_ordPos, card_ordPos]; exact isoInvariant_constructive h

end Iso

end TDLean.Biology.ConstructiveCount
