/-
  TDLean.Audit.FactorWave20 -- axiom guards for: Factor wave 20: the Redheffer determinant is the Mertens function, with no axioms (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureRedheffer

/-! ### Factor wave 20: the Redheffer determinant is the Mertens function, with no axioms (no Classical.choice, no propext, no Quot.sound)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.pneg

/-- info: 'TDLean.Factor.Pure.zeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeq

/-- info: 'TDLean.Factor.Pure.zeq_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeq_symm

/-- info: 'TDLean.Factor.Pure.zeq_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeq_trans

/-- info: 'TDLean.Factor.Pure.zeq_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeq_padd

/-- info: 'TDLean.Factor.Pure.zeq_pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeq_pneg

/-- info: 'TDLean.Factor.Pure.zeq_nsmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeq_nsmul

/-- info: 'TDLean.Factor.Pure.sg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg

/-- info: 'TDLean.Factor.Pure.sg_pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg_pneg

/-- info: 'TDLean.Factor.Pure.sg_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg_self

/-- info: 'TDLean.Factor.Pure.sg_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg_add

/-- info: 'TDLean.Factor.Pure.sg_double' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg_double

/-- info: 'TDLean.Factor.Pure.sg_odd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg_odd

/-- info: 'TDLean.Factor.Pure.sg_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg_padd

/-- info: 'TDLean.Factor.Pure.sg_nsmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg_nsmul

/-- info: 'TDLean.Factor.Pure.sg_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.sg_zero

/-- info: 'TDLean.Factor.Pure.zeq_sg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.zeq_sg

/-- info: 'TDLean.Factor.Pure.csum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.csum

/-- info: 'TDLean.Factor.Pure.csum_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.csum_congr

/-- info: 'TDLean.Factor.Pure.csum_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.csum_zero

/-- info: 'TDLean.Factor.Pure.csum_first' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.csum_first

/-- info: 'TDLean.Factor.Pure.skip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.skip

/-- info: 'TDLean.Factor.Pure.skip_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.skip_le

/-- info: 'TDLean.Factor.Pure.skip_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.skip_lt

/-- info: 'TDLean.Factor.Pure.skip_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.skip_ge

/-- info: 'TDLean.Factor.Pure.del' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.del

/-- info: 'TDLean.Factor.Pure.detN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detN

/-- info: 'TDLean.Factor.Pure.detRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detRow

/-- info: 'TDLean.Factor.Pure.detN_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detN_succ

/-- info: 'TDLean.Factor.Pure.detRow_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detRow_zero

/-- info: 'TDLean.Factor.Pure.detRow_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detRow_one

/-- info: 'TDLean.Factor.Pure.detN_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detN_congr

/-- info: 'TDLean.Factor.Pure.detN_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detN_two

/-- info: 'TDLean.Factor.Pure.dvdInd_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.dvdInd_self

/-- info: 'TDLean.Factor.Pure.dvdInd_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.dvdInd_one

/-- info: 'TDLean.Factor.Pure.dvdInd_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.dvdInd_lt

/-- info: 'TDLean.Factor.Pure.Rmat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Rmat

/-- info: 'TDLean.Factor.Pure.Hmat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Hmat

/-- info: 'TDLean.Factor.Pure.Gmat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Gmat

/-- info: 'TDLean.Factor.Pure.Gmat_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Gmat_lt

/-- info: 'TDLean.Factor.Pure.Gmat_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Gmat_ge

/-- info: 'TDLean.Factor.Pure.Ssum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Ssum

/-- info: 'TDLean.Factor.Pure.Ssum_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Ssum_self

/-- info: 'TDLean.Factor.Pure.detG_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detG_step

/-- info: 'TDLean.Factor.Pure.detG_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detG_zero

/-- info: 'TDLean.Factor.Pure.detG_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detG_succ

/-- info: 'TDLean.Factor.Pure.detH_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detH_succ

/-- info: 'TDLean.Factor.Pure.detG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detG

/-- info: 'TDLean.Factor.Pure.detH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detH

/-- info: 'TDLean.Factor.Pure.detR_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detR_step

/-- info: 'TDLean.Factor.Pure.redheffer_zeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.redheffer_zeq

/-- info: 'TDLean.Factor.Pure.redheffer_det' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.redheffer_det

/-- info: 'TDLean.Factor.Pure.detR_four' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detR_four

/-- info: 'TDLean.Factor.Pure.mertens_four' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mertens_four

/-- info: 'TDLean.Factor.Pure.detR_seven' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.detR_seven

/-- info: 'TDLean.Factor.Pure.mertens_seven' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mertens_seven

