/-
  TDLean.Audit.PureRealWave47 -- axiom guards for: H9: limits in C and power series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSeries

/-! ### H9: limits in C and power series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.abs_le_of_near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_le_of_near

/-- info: 'TDLean.PureReal.C.CauchySeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.CauchySeq

/-- info: 'TDLean.PureReal.C.CauchySeq.reSeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.CauchySeq.reSeq

/-- info: 'TDLean.PureReal.C.CauchySeq.imSeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.CauchySeq.imSeq

/-- info: 'TDLean.PureReal.C.CauchySeq.lim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.CauchySeq.lim

/-- info: 'TDLean.PureReal.C.CauchySeq.lim_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.CauchySeq.lim_spec

/-- info: 'TDLean.PureReal.C.eqv_zero_of_n1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eqv_zero_of_n1

/-- info: 'TDLean.PureReal.C.subbackR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subbackR

/-- info: 'TDLean.PureReal.C.eqv_of_n1_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eqv_of_n1_sub

/-- info: 'TDLean.PureReal.C.ssL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ssL

/-- info: 'TDLean.PureReal.C.ssR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ssR

/-- info: 'TDLean.PureReal.C.sub_split_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sub_split_eqv

/-- info: 'TDLean.PureReal.C.negsubL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negsubL

/-- info: 'TDLean.PureReal.C.negsubR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negsubR

/-- info: 'TDLean.PureReal.C.n1_sub_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_sub_comm

/-- info: 'TDLean.PureReal.C.CauchySeq.lim_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.CauchySeq.lim_eqv

/-- info: 'TDLean.PureReal.C.pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow

/-- info: 'TDLean.PureReal.C.psumN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumN

/-- info: 'TDLean.PureReal.C.pow_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow_respects

/-- info: 'TDLean.PureReal.C.psumN_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumN_respects

/-- info: 'TDLean.PureReal.C.pow_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow_bound

/-- info: 'TDLean.PureReal.C.ExpCoeffs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ExpCoeffs

/-- info: 'TDLean.PureReal.C.tm_scale_nat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_scale_nat

/-- info: 'TDLean.PureReal.C.term_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.term_bound

/-- info: 'TDLean.PureReal.C.pstepL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pstepL

/-- info: 'TDLean.PureReal.C.pstepR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pstepR

/-- info: 'TDLean.PureReal.C.psum_step_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum_step_eqv

/-- info: 'TDLean.PureReal.C.subselfL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subselfL

/-- info: 'TDLean.PureReal.C.psum_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum_tail

/-- info: 'TDLean.PureReal.C.psum_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum_close

/-- info: 'TDLean.PureReal.C.psumμ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumμ

/-- info: 'TDLean.PureReal.C.psum_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum_err

/-- info: 'TDLean.PureReal.C.psumSeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumSeq

/-- info: 'TDLean.PureReal.C.psum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum

/-- info: 'TDLean.PureReal.C.psum_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum_spec

/-- info: 'TDLean.PureReal.C.psum_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum_respects
