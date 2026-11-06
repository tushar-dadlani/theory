/-
  TDLean.Audit.PureRealWave72 -- axiom guards for: H34: CLine.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLine

/-! ### H34: CLine

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.dlim_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dlim_algL

/-- info: 'TDLean.PureReal.C.dlim_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dlim_algR

/-- info: 'TDLean.PureReal.C.dlim_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dlim_alg

/-- info: 'TDLean.PureReal.C.addsub4_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addsub4_algL

/-- info: 'TDLean.PureReal.C.addsub4_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addsub4_algR

/-- info: 'TDLean.PureReal.C.addsub4_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addsub4_alg

/-- info: 'TDLean.PureReal.C.dsucc_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsucc_algL

/-- info: 'TDLean.PureReal.C.dsucc_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsucc_algR

/-- info: 'TDLean.PureReal.C.dsucc_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsucc_alg

/-- info: 'TDLean.PureReal.C.swapL4_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.swapL4_algL

/-- info: 'TDLean.PureReal.C.swapL4_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.swapL4_algR

/-- info: 'TDLean.PureReal.C.swapL4_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.swapL4_alg

/-- info: 'TDLean.PureReal.C.assocL3_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.assocL3_algL

/-- info: 'TDLean.PureReal.C.assocL3_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.assocL3_algR

/-- info: 'TDLean.PureReal.C.assocL3_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.assocL3_alg

/-- info: 'TDLean.PureReal.C.dLim_eqv_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_eqv_of

/-- info: 'TDLean.PureReal.C.dsum_add'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_add'

/-- info: 'TDLean.PureReal.C.dsum_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_cmul

/-- info: 'TDLean.PureReal.C.dsum_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_succ

/-- info: 'TDLean.PureReal.C.two_k_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_k_eqv

/-- info: 'TDLean.PureReal.C.four_k_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.four_k_eqv

/-- info: 'TDLean.PureReal.C.dLim_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_congr

/-- info: 'TDLean.PureReal.C.dLim_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_add

/-- info: 'TDLean.PureReal.C.dLim_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_cmul

/-- info: 'TDLean.PureReal.C.dLim_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_succ

/-- info: 'TDLean.PureReal.C.DBound_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DBound_add

/-- info: 'TDLean.PureReal.C.DBound_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.DBound_cmul

/-- info: 'TDLean.PureReal.C.LocUC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LocUC

/-- info: 'TDLean.PureReal.C.RDecay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.RDecay

/-- info: 'TDLean.PureReal.C.R.self_sub_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.self_sub_eqv

/-- info: 'TDLean.PureReal.C.locuc_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.locuc_respects

/-- info: 'TDLean.PureReal.C.pc_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pc_uc

/-- info: 'TDLean.PureReal.C.hpiece' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hpiece

/-- info: 'TDLean.PureReal.C.hpiece_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hpiece_bound

/-- info: 'TDLean.PureReal.C.HInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HInt

/-- info: 'TDLean.PureReal.C.HInt_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HInt_congr

/-- info: 'TDLean.PureReal.C.HInt_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HInt_add

/-- info: 'TDLean.PureReal.C.HInt_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HInt_cmul

/-- info: 'TDLean.PureReal.step_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.step_eqv

/-- info: 'TDLean.PureReal.pt_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.pt_eqv

/-- info: 'TDLean.PureReal.R.integral_endpoints' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_endpoints

/-- info: 'TDLean.PureReal.C.intI_endpoints' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_endpoints
