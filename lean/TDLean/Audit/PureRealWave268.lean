/-
  TDLean.Audit.PureRealWave268 -- axiom guards for: PureReal H228 (CEMBridge308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CEMBridge308

/-! ### PureReal H228 (CEMBridge308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.lim_eqv_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.lim_eqv_of

/-- info: 'TDLean.PureReal.C.zero_add_eqvB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero_add_eqvB

/-- info: 'TDLean.PureReal.C.zp_zsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zp_zsum

/-- info: 'TDLean.PureReal.C.esum_dsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_dsum

/-- info: 'TDLean.PureReal.C.inv_invA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_invA

/-- info: 'TDLean.PureReal.C.emterm_eqvK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emterm_eqvK

/-- info: 'TDLean.PureReal.C.tailC_eqv_dLim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tailC_eqv_dLim

/-- info: 'TDLean.PureReal.C.br_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.br_alg

/-- info: 'TDLean.PureReal.C.zetaE_eqv_zetaEK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE_eqv_zetaEK

/-- info: 'TDLean.PureReal.C.zetaE_eqv_zetaC'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE_eqv_zetaC'
