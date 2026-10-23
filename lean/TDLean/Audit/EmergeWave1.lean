/-
  TDLean.Audit.EmergeWave1 -- axiom guards for: Emergence of counting and order -- S1-S4: order from preserved succession, counting as an invariant, minimality, symbols.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Emerge.Count
import TDLean.Emerge.Succ
import TDLean.Emerge.Symbols

/-! ### Emergence of counting and order -- S1-S4: order from preserved succession, counting as an invariant, minimality, symbols

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Emerge.reach_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.reach_trans

/-- info: 'TDLean.Emerge.covering' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.covering

/-- info: 'TDLean.Emerge.not_back' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.not_back

/-- info: 'TDLean.Emerge.le_antisymm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.le_antisymm

/-- info: 'TDLean.Emerge.le_total' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.le_total

/-- info: 'TDLean.Emerge.lt_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.lt_succ

/-- info: 'TDLean.Emerge.nat_reach_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.nat_reach_iff

/-- info: 'TDLean.Emerge.cycle_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.cycle_inj

/-- info: 'TDLean.Emerge.cycle_gen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.cycle_gen

/-- info: 'TDLean.Emerge.cycle_ret' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.cycle_ret

/-- info: 'TDLean.Emerge.cycle_not_antisymm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.cycle_not_antisymm

/-- info: 'TDLean.Emerge.split_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.split_inj

/-- info: 'TDLean.Emerge.split_noret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.split_noret

/-- info: 'TDLean.Emerge.split_not_total' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.split_not_total

/-- info: 'TDLean.Emerge.sat_noret' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.sat_noret

/-- info: 'TDLean.Emerge.sat_gen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.sat_gen

/-- info: 'TDLean.Emerge.sat_not_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.sat_not_inj

/-- info: 'TDLean.Emerge.count_invariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.count_invariant

/-- info: 'TDLean.Emerge.count_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.count_mono

/-- info: 'TDLean.Emerge.count_faithful' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.count_faithful

/-- info: 'TDLean.Emerge.dup_breaks' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.dup_breaks

/-- info: 'TDLean.Emerge.unit_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.unit_count

/-- info: 'TDLean.Emerge.sat_collapse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.sat_collapse

/-- info: 'TDLean.Emerge.unary_no_delimit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.unary_no_delimit

/-- info: 'TDLean.Emerge.unary_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.unary_comm

/-- info: 'TDLean.Emerge.unary_order_lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.unary_order_lost

/-- info: 'TDLean.Emerge.code_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.code_split

/-- info: 'TDLean.Emerge.code_prefix_free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.code_prefix_free

/-- info: 'TDLean.Emerge.encSeq_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.encSeq_inj

/-- info: 'TDLean.Emerge.order_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.order_preserved

/-- info: 'TDLean.Emerge.enc_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.enc_split

/-- info: 'TDLean.Emerge.enc_prefix_free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.enc_prefix_free

/-- info: 'TDLean.Emerge.enc_inj' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.enc_inj

/-- info: 'TDLean.Emerge.bool_noncomm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Emerge.bool_noncomm

