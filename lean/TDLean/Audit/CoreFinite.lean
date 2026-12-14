/-
  TDLean.Audit.CoreFinite -- axiom guards for the Mathlib-free finite counting library
  (Core.FiniteList, Core.FiniteEnum, Core.FiniteRange, Core.CountingFinite; step 4).
  Every declaration is within [propext, Quot.sound].

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.FiniteRange
import TDLean.Core.CountingFinite

/-! ### Finite enumeration and counting, Mathlib-free (step 4)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.Finite.SumLaws.add_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.SumLaws.add_zero

/-- info: 'TDLean.Core.Finite.SumLaws.add_left_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.SumLaws.add_left_comm

/-- info: 'TDLean.Core.Finite.SumLaws.add_add_add_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.SumLaws.add_add_add_comm

/-- info: 'TDLean.Core.Finite.mem_cons_iff'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_cons_iff'

/-- info: 'TDLean.Core.Finite.mem_of_mem_cons_of_ne' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_of_mem_cons_of_ne

/-- info: 'TDLean.Core.Finite.not_mem_nil'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.not_mem_nil'

/-- info: 'TDLean.Core.Finite.mem_append_iff'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_append_iff'

/-- info: 'TDLean.Core.Finite.mem_map_iff'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_map_iff'

/-- info: 'TDLean.Core.Finite.mem_flatMap_iff'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_flatMap_iff'

/-- info: 'TDLean.Core.Finite.mem_filter_iff'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_filter_iff'

/-- info: 'TDLean.Core.Finite.mem_range_iff'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_range_iff'

/-- info: 'TDLean.Core.Finite.mem_range'_iff'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_range'_iff'

/-- info: 'TDLean.Core.Finite.nodup_cons_iff'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_cons_iff'

/-- info: 'TDLean.Core.Finite.nodup_nil'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_nil'

/-- info: 'TDLean.Core.Finite.nodup_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_map

/-- info: 'TDLean.Core.Finite.nodup_filter' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_filter

/-- info: 'TDLean.Core.Finite.nodup_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_append

/-- info: 'TDLean.Core.Finite.nodup_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_flatMap

/-- info: 'TDLean.Core.Finite.nodup_range' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_range

/-- info: 'TDLean.Core.Finite.nodup_range'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_range'

/-- info: 'TDLean.Core.Finite.nodup_finRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_finRange

/-- info: 'TDLean.Core.Finite.length_filter_lt_of_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_filter_lt_of_mem

/-- info: 'TDLean.Core.Finite.length_le_length_of_injOn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_le_length_of_injOn

/-- info: 'TDLean.Core.Finite.length_eq_length_of_mem_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_eq_length_of_mem_iff

/-- info: 'TDLean.Core.Finite.length_flatMap_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_flatMap_const

/-- info: 'TDLean.Core.Finite.filter_true'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.filter_true'

/-- info: 'TDLean.Core.Finite.length_filter_add_length_filter_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_filter_add_length_filter_not

/-- info: 'TDLean.Core.Finite.length_filter_or_add_length_filter_and' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_filter_or_add_length_filter_and

/-- info: 'TDLean.Core.Finite.length_filter_le_length_filter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_filter_le_length_filter

/-- info: 'TDLean.Core.Finite.length_filter_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_filter_congr

/-- info: 'TDLean.Core.Finite.length_filter_pos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_filter_pos_iff

/-- info: 'TDLean.Core.Finite.length_filter_eq_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_filter_eq_zero_iff

/-- info: 'TDLean.Core.Finite.length_filter_eq_of_mem_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_filter_eq_of_mem_iff

/-- info: 'TDLean.Core.Finite.sum_map_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_nil

/-- info: 'TDLean.Core.Finite.sum_map_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_cons

/-- info: 'TDLean.Core.Finite.sum_map_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_append

/-- info: 'TDLean.Core.Finite.sum_map_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_add

/-- info: 'TDLean.Core.Finite.sum_map_flatMap' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_flatMap

/-- info: 'TDLean.Core.Finite.sum_map_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_congr

/-- info: 'TDLean.Core.Finite.sum_map_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_zero

/-- info: 'TDLean.Core.Finite.sum_map_eq_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_eq_single

/-- info: 'TDLean.Core.Finite.sum_map_eq_add_of_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_eq_add_of_two

/-- info: 'TDLean.Core.Finite.sum_map_ite_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_ite_one

/-- info: 'TDLean.Core.Finite.sum_map_le_sum_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_le_sum_map

/-- info: 'TDLean.Core.Finite.sum_map_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_map_nonneg

/-- info: 'TDLean.Core.Finite.Enumeration.ofList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.Enumeration.ofList

/-- info: 'TDLean.Core.Finite.Enumeration.ofEquiv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.Enumeration.ofEquiv

/-- info: 'TDLean.Core.Finite.Enumeration.toEnum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.Enumeration.toEnum

/-- info: 'TDLean.Core.Finite.prodList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.prodList

/-- info: 'TDLean.Core.Finite.mem_prodList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_prodList

/-- info: 'TDLean.Core.Finite.nodup_prodList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_prodList

/-- info: 'TDLean.Core.Finite.length_prodList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_prodList

/-- info: 'TDLean.Core.Finite.subtypeList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.subtypeList

/-- info: 'TDLean.Core.Finite.mem_subtypeList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_subtypeList

/-- info: 'TDLean.Core.Finite.nodup_subtypeList' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_subtypeList

/-- info: 'TDLean.Core.Finite.length_subtypeList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_subtypeList

/-- info: 'TDLean.Core.Finite.pfuns' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.pfuns

/-- info: 'TDLean.Core.Finite.mem_pfuns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_pfuns

/-- info: 'TDLean.Core.Finite.nodup_pfuns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_pfuns

/-- info: 'TDLean.Core.Finite.length_pfuns' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_pfuns

/-- info: 'TDLean.Core.Finite.card' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card

/-- info: 'TDLean.Core.Finite.count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count

/-- info: 'TDLean.Core.Finite.sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum

/-- info: 'TDLean.Core.Finite.decForall' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.decForall

/-- info: 'TDLean.Core.Finite.decExists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.decExists

/-- info: 'TDLean.Core.Finite.decEqPi' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.decEqPi

/-- info: 'TDLean.Core.Finite.card_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_fin

/-- info: 'TDLean.Core.Finite.card_prod' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_prod

/-- info: 'TDLean.Core.Finite.card_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_sum

/-- info: 'TDLean.Core.Finite.card_option' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_option

/-- info: 'TDLean.Core.Finite.card_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_pi

/-- info: 'TDLean.Core.Finite.card_subtype' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_subtype

/-- info: 'TDLean.Core.Finite.count_le_card' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_le_card

/-- info: 'TDLean.Core.Finite.count_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_true

/-- info: 'TDLean.Core.Finite.count_add_count_not' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_add_count_not

/-- info: 'TDLean.Core.Finite.count_or_add_count_and' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_or_add_count_and

/-- info: 'TDLean.Core.Finite.count_le_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_le_count

/-- info: 'TDLean.Core.Finite.count_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_congr

/-- info: 'TDLean.Core.Finite.count_pos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_pos_iff

/-- info: 'TDLean.Core.Finite.count_eq_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_eq_zero_iff

/-- info: 'TDLean.Core.Finite.count_eq_card_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_eq_card_iff

/-- info: 'TDLean.Core.Finite.count_eq_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_eq_length

/-- info: 'TDLean.Core.Finite.card_eq_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_eq_length

/-- info: 'TDLean.Core.Finite.count_le_count_of_injOn' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_le_count_of_injOn

/-- info: 'TDLean.Core.Finite.card_le_card_of_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_le_card_of_injective

/-- info: 'TDLean.Core.Finite.count_eq_count_of_bijection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_eq_count_of_bijection

/-- info: 'TDLean.Core.Finite.card_eq_card_of_bijection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.card_eq_card_of_bijection

/-- info: 'TDLean.Core.Finite.sum_congr' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_congr

/-- info: 'TDLean.Core.Finite.sum_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_add

/-- info: 'TDLean.Core.Finite.sum_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_zero

/-- info: 'TDLean.Core.Finite.sum_prod' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_prod

/-- info: 'TDLean.Core.Finite.sum_eq_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_eq_single

/-- info: 'TDLean.Core.Finite.sum_ite_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_ite_one

/-- info: 'TDLean.Core.Finite.count_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_prod

/-- info: 'TDLean.Core.Finite.sum_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_le

/-- info: 'TDLean.Core.Finite.sum_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_nonneg

/-- info: 'TDLean.Core.Finite.range_eq_range'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.range_eq_range'

/-- info: 'TDLean.Core.Finite.range'_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.range'_append

/-- info: 'TDLean.Core.Finite.range'_eq_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.range'_eq_map

/-- info: 'TDLean.Core.Finite.map_val_finRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.map_val_finRange

/-- info: 'TDLean.Core.Finite.sumRange' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange

/-- info: 'TDLean.Core.Finite.countRange' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.countRange

/-- info: 'TDLean.Core.Finite.sumRange_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_zero

/-- info: 'TDLean.Core.Finite.sumRange_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_congr

/-- info: 'TDLean.Core.Finite.countRange_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.countRange_congr

/-- info: 'TDLean.Core.Finite.sumRange_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_succ

/-- info: 'TDLean.Core.Finite.sumRange_eq_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_eq_zero

/-- info: 'TDLean.Core.Finite.sumRange_add_fun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_add_fun

/-- info: 'TDLean.Core.Finite.sumRange_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_add

/-- info: 'TDLean.Core.Finite.sumRange_eq_single' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_eq_single

/-- info: 'TDLean.Core.Finite.sumRange_eq_add_of_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_eq_add_of_two

/-- info: 'TDLean.Core.Finite.sumRange_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_split

/-- info: 'TDLean.Core.Finite.countRange_eq_sumRange' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.countRange_eq_sumRange

/-- info: 'TDLean.Core.Finite.countRange_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.countRange_le

/-- info: 'TDLean.Core.Finite.sumRange_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_le

/-- info: 'TDLean.Core.Finite.sumRange_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumRange_nonneg

/-- info: 'TDLean.Core.Finite.sum_fin_eq_sumRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sum_fin_eq_sumRange

/-- info: 'TDLean.Core.Finite.count_fin_eq_countRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.count_fin_eq_countRange

/-- info: 'TDLean.Core.Finite.Ico' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.Ico

/-- info: 'TDLean.Core.Finite.Icc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.Icc

/-- info: 'TDLean.Core.Finite.mem_Ico' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_Ico

/-- info: 'TDLean.Core.Finite.mem_Icc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_Icc

/-- info: 'TDLean.Core.Finite.nodup_Ico' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_Ico

/-- info: 'TDLean.Core.Finite.nodup_Icc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_Icc

/-- info: 'TDLean.Core.Finite.length_Icc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.length_Icc

/-- info: 'TDLean.Core.Finite.sumIco' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIco

/-- info: 'TDLean.Core.Finite.sumIcc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIcc

/-- info: 'TDLean.Core.Finite.countIcc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.countIcc

/-- info: 'TDLean.Core.Finite.sumIco_eq_sumRange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIco_eq_sumRange

/-- info: 'TDLean.Core.Finite.sumIcc_eq_sumIco' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIcc_eq_sumIco

/-- info: 'TDLean.Core.Finite.sumIco_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIco_congr

/-- info: 'TDLean.Core.Finite.sumIco_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIco_split

/-- info: 'TDLean.Core.Finite.countIcc_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.countIcc_congr

/-- info: 'TDLean.Core.Finite.IccInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.IccInt

/-- info: 'TDLean.Core.Finite.mem_IccInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.mem_IccInt

/-- info: 'TDLean.Core.Finite.nodup_IccInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.nodup_IccInt

/-- info: 'TDLean.Core.Finite.sumIccInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIccInt

/-- info: 'TDLean.Core.Finite.sumIccInt_eq_sumRange' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.sumIccInt_eq_sumRange

/-- info: 'TDLean.Core.Finite.findBelow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.findBelow

/-- info: 'TDLean.Core.Finite.findBelow_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.findBelow_spec

/-- info: 'TDLean.Core.Finite.findBelow_isSome' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Finite.findBelow_isSome

/-- info: 'TDLean.Core.CountingFinite.enumPoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingFinite.enumPoint

/-- info: 'TDLean.Core.CountingFinite.card_point_constructive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.CountingFinite.card_point_constructive
