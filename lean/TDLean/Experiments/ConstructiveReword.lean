/-
  TDLean.Experiments.ConstructiveReword -- constructive counterpart (step 2 of
  `docs/constructive/README.md`) of `Experiments.PLDDT.kd_facts`, whose statement contains
  `Fintype.card AminoAcid` over a derived `Fintype` (choice in the statement).

  `kd_facts_list` states the count with an explicit duplicate-free list of all twenty amino
  acids; `kd_facts_of_list` recovers the original (through mathlib's `Finset`, with choice).
-/
import TDLean.Experiments.PLDDT
import TDLean.Core.ConstructiveRewordEnum

namespace TDLean.Experiments.ConstructiveReword

open TDLean.Experiments.PLDDT TDLean.Experiments.PLDDT.AminoAcid

/-- Counterpart of `kd_facts` (explicit-data). -/
theorem kd_facts_list :
    (∃ l : List AminoAcid, l.Nodup ∧ (∀ a, a ∈ l) ∧ l.length = 20) ∧
    (∀ a, -4500 ≤ kd a ∧ kd a ≤ 4500) ∧
    kd Ile = 4500 ∧ kd Arg = -4500 ∧ (∀ a, kd a ≤ kd Ile) ∧ (∀ a, kd Arg ≤ kd a) :=
  ⟨⟨AminoAcid.enumList, by decide, fun a => by cases a <;> decide, rfl⟩,
    fun a => by cases a <;> decide, rfl, rfl, fun a => by cases a <;> decide,
    fun a => by cases a <;> decide⟩

/-- The counterpart implies the original (uses choice, through mathlib's `Finset`). -/
theorem kd_facts_of_list :
    Fintype.card AminoAcid = 20 ∧ (∀ a, -4500 ≤ kd a ∧ kd a ≤ 4500) ∧
    kd Ile = 4500 ∧ kd Arg = -4500 ∧ (∀ a, kd a ≤ kd Ile) ∧ (∀ a, kd Arg ≤ kd a) :=
  ⟨TDLean.Core.ConstructiveRewordEnum.card_of_list kd_facts_list.1, kd_facts_list.2⟩

end TDLean.Experiments.ConstructiveReword
