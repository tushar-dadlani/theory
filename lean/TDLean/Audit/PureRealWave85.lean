/-
  TDLean.Audit.PureRealWave85 -- axiom guards for: H45: CZetaMisc.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CZetaMisc

/-! ### H45: CZetaMisc

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.lnat_le_nat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.lnat_le_nat

/-- info: 'TDLean.PureReal.R.add_nonneg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_nonneg'

/-- info: 'TDLean.PureReal.R.zero_add0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.zero_add0

/-- info: 'TDLean.PureReal.R.add_zero0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_zero0

/-- info: 'TDLean.PureReal.R.r4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.r4

/-- info: 'TDLean.PureReal.R.fsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.fsum

/-- info: 'TDLean.PureReal.R.fsum_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.fsum_nonneg

/-- info: 'TDLean.PureReal.R.fsum_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.fsum_congr

/-- info: 'TDLean.PureReal.R.fsum_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.fsum_smul

/-- info: 'TDLean.PureReal.R.abs_sub_seq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sub_seq

/-- info: 'TDLean.PureReal.R.neg_le_of_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.neg_le_of_abs_le

/-- info: 'TDLean.PureReal.R.abs_of_nonpos'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_of_nonpos'

/-- info: 'TDLean.PureReal.C.addback_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addback_algL

/-- info: 'TDLean.PureReal.C.addback_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addback_algR

/-- info: 'TDLean.PureReal.C.addback_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addback_alg

/-- info: 'TDLean.PureReal.C.uniq_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uniq_algL

/-- info: 'TDLean.PureReal.C.uniq_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uniq_algR

/-- info: 'TDLean.PureReal.C.uniq_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uniq_alg

/-- info: 'TDLean.PureReal.C.du_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.du_algL

/-- info: 'TDLean.PureReal.C.du_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.du_algR

/-- info: 'TDLean.PureReal.C.du_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.du_alg

/-- info: 'TDLean.PureReal.C.ds_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ds_algL

/-- info: 'TDLean.PureReal.C.ds_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ds_algR

/-- info: 'TDLean.PureReal.C.ds_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ds_alg

/-- info: 'TDLean.PureReal.C.normSq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_nonneg

/-- info: 'TDLean.PureReal.C.mq_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mq_add

/-- info: 'TDLean.PureReal.C.mq_succ_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mq_succ_eqv

/-- info: 'TDLean.PureReal.C.le_mq_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_mq_sum

/-- info: 'TDLean.PureReal.C.eN1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eN1

/-- info: 'TDLean.PureReal.C.e_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.e_le

/-- info: 'TDLean.PureReal.C.div_out1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.div_out1

/-- info: 'TDLean.PureReal.C.dsum_n1_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_n1_le

/-- info: 'TDLean.PureReal.C.dlim_n1_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dlim_n1_le

/-- info: 'TDLean.PureReal.C.dsum_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_sub

/-- info: 'TDLean.PureReal.C.etaDB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.etaDB

/-- info: 'TDLean.PureReal.C.etaD_n1_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.etaD_n1_le

/-- info: 'TDLean.PureReal.C.normSq_le_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_le_sq

/-- info: 'TDLean.PureReal.C.zetaC_n1_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaC_n1_le

/-- info: 'TDLean.PureReal.C.zetaCD_n1_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaCD_n1_le

/-- info: 'TDLean.PureReal.C.inv_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_unique

/-- info: 'TDLean.PureReal.C.inv_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_resp

/-- info: 'TDLean.PureReal.C.inv_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_respects

/-- info: 'TDLean.PureReal.C.zetaC_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaC_resp

/-- info: 'TDLean.PureReal.C.CDom_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.CDom_respects

/-- info: 'TDLean.PureReal.C.deriv_unique_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.deriv_unique_core
