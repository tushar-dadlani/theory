/-
  TDLean.Audit.CoreFiniteBridge -- axiom guards for the bridge from the core finite counts to
  mathlib's Finset.card / Fintype.card / sums (Core.FiniteBridge, classical where it touches
  Finset.range or Finset.Icc), and for the choice-free enumeration of ZMod p
  (NumberTheory.ZModEnumeration; step 4).
-/
import TDLean.Core.FiniteBridge
import TDLean.NumberTheory.ZModEnumeration

/-! ### Finite counting bridge and ZMod enumeration (step 4)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.Finite.finset_card_eq_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.finset_card_eq_length

/-- info: 'TDLean.Core.Finite.finset_sum_eq_list_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.finset_sum_eq_list_sum

/-- info: 'TDLean.Core.Finite.univ_eq_enumeration' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.univ_eq_enumeration

/-- info: 'TDLean.Core.Finite.card_eq_fintype_card' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_eq_fintype_card

/-- info: 'TDLean.Core.Finite.count_eq_card_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_eq_card_filter

/-- info: 'TDLean.Core.Finite.card_filter_eq_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_filter_eq_count

/-- info: 'TDLean.Core.Finite.sum_eq_finset_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_eq_finset_sum

/-- info: 'TDLean.Core.Finite.sumRange_eq_sum_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_eq_sum_range

/-- info: 'TDLean.Core.Finite.countRange_eq_card_filter_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.countRange_eq_card_filter_range

/-- info: 'TDLean.Core.Finite.countIcc_eq_card_filter_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.countIcc_eq_card_filter_Icc

/-- info: 'TDLean.Core.Finite.sumIcc_eq_sum_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIcc_eq_sum_Icc

/-- info: 'TDLean.Core.Finite.sumIccInt_eq_sum_Icc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIccInt_eq_sum_Icc

/-- info: 'TDLean.NumberTheory.ZModEnumeration.natCast_inj_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ZModEnumeration.natCast_inj_of_lt

/-- info: 'TDLean.NumberTheory.ZModEnumeration.card_zmod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ZModEnumeration.card_zmod

/-- info: 'TDLean.NumberTheory.ZModEnumeration.sum_zmod_eq_sumRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ZModEnumeration.sum_zmod_eq_sumRange

/-- info: 'TDLean.NumberTheory.ZModEnumeration.count_zmod_eq_countRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.ZModEnumeration.count_zmod_eq_countRange
