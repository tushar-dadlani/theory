/-
  TDLean.Audit.FactorWave16 -- axiom guards for: Factor wave 16: the Mertens function and the Mertens identity with no axioms
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureMertens

/-! ### Factor wave 16: the Mertens function and the Mertens identity with no axioms

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.rsum_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.rsum_padd

/-- info: 'TDLean.Factor.Pure.rsum_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.rsum_congr

/-- info: 'TDLean.Factor.Pure.rsum_extend' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.rsum_extend

/-- info: 'TDLean.Factor.Pure.rsum_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.rsum_single

/-- info: 'TDLean.Factor.Pure.rsum_swap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.rsum_swap

/-- info: 'TDLean.Factor.Pure.ind_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.ind_cons

/-- info: 'TDLean.Factor.Pure.cntV_consAll' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.cntV_consAll

/-- info: 'TDLean.Factor.Pure.cntV_subsK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.cntV_subsK

/-- info: 'TDLean.Factor.Pure.cnt_subs_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.cnt_subs_pos

/-- info: 'TDLean.Factor.Pure.cnt_subs_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.cnt_subs_neg

/-- info: 'TDLean.Factor.Pure.allV_subs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.allV_subs

/-- info: 'TDLean.Factor.Pure.gsum_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.gsum_count

/-- info: 'TDLean.Factor.Pure.cnt_divisor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.cnt_divisor

/-- info: 'TDLean.Factor.Pure.musum_divisors_range' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.musum_divisors_range

/-- info: 'TDLean.Factor.Pure.mertens' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mertens

/-- info: 'TDLean.Factor.Pure.mertens_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mertens_bound

/-- info: 'TDLean.Factor.Pure.mertens_10' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mertens_10

/-- info: 'TDLean.Factor.Pure.fl_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.fl_spec

/-- info: 'TDLean.Factor.Pure.rsum_dvdInd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.rsum_dvdInd

/-- info: 'TDLean.Factor.Pure.sum_mobius' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sum_mobius

/-- info: 'TDLean.Factor.Pure.mertens_identity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mertens_identity

/-- info: 'TDLean.Factor.Pure.fl_10' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.fl_10
