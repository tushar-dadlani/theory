/-
  TDLean.Audit.PureRealWave50 -- axiom guards for: H12: power series with a finite radius.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRadius

/-! ### H12: power series with a finite radius

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.rad' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.rad

/-- info: 'TDLean.PureReal.qpw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qpw

/-- info: 'TDLean.PureReal.rad_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.rad_nonneg

/-- info: 'TDLean.PureReal.rad_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.rad_le_one

/-- info: 'TDLean.PureReal.qmul_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qmul_one

/-- info: 'TDLean.PureReal.qpw_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qpw_nonneg

/-- info: 'TDLean.PureReal.rad_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.rad_step

/-- info: 'TDLean.PureReal.qpw_decay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qpw_decay

/-- info: 'TDLean.PureReal.qpw_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qpw_small

/-- info: 'TDLean.PureReal.sub_le_self'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sub_le_self'

/-- info: 'TDLean.PureReal.radμ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.radμ

/-- info: 'TDLean.PureReal.rad_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.rad_err

/-- info: 'TDLean.PureReal.C.qpw_nonneg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qpw_nonneg'

/-- info: 'TDLean.PureReal.C.pow_bound_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow_bound_q

/-- info: 'TDLean.PureReal.C.rad_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rad_tail

/-- info: 'TDLean.PureReal.C.rad_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rad_close

/-- info: 'TDLean.PureReal.C.radSeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.radSeq

/-- info: 'TDLean.PureReal.C.psumT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumT

/-- info: 'TDLean.PureReal.C.psumT_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumT_spec

/-- info: 'TDLean.PureReal.C.psumT_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumT_eqv

/-- info: 'TDLean.PureReal.qpw_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qpw_mul

/-- info: 'TDLean.PureReal.qpw_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qpw_one

/-- info: 'TDLean.PureReal.C.RhoCoeffs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.RhoCoeffs

/-- info: 'TDLean.PureReal.C.term_bound_rho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.term_bound_rho

/-- info: 'TDLean.PureReal.C.psumRho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumRho

/-- info: 'TDLean.PureReal.C.psumRho_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumRho_spec

/-- info: 'TDLean.PureReal.C.psumRho_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumRho_respects

/-- info: 'TDLean.PureReal.C.powStepL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.powStepL

/-- info: 'TDLean.PureReal.C.powStepR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.powStepR

/-- info: 'TDLean.PureReal.C.pow_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow_step

/-- info: 'TDLean.PureReal.C.pow_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow_mul

/-- info: 'TDLean.PureReal.C.psumN_terms' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumN_terms
