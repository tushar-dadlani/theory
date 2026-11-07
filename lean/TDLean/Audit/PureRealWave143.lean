/-
  TDLean.Audit.PureRealWave143 -- axiom guards for: H103: CMuSeries.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMuSeries

/-! ### H103: CMuSeries

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.cxSym' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cxSym

/-- info: 'TDLean.PureReal.C.cxPair' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cxPair

/-- info: 'TDLean.PureReal.C.cxPair_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cxPair_padd

/-- info: 'TDLean.PureReal.C.esum_rsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_rsum

/-- info: 'TDLean.PureReal.C.cxPair_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cxPair_zero

/-- info: 'TDLean.PureReal.C.pickC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pickC

/-- info: 'TDLean.PureReal.C.sym_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sym_one

/-- info: 'TDLean.PureReal.C.sym_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sym_zero

/-- info: 'TDLean.PureReal.C.pick_sym' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pick_sym

/-- info: 'TDLean.PureReal.C.pick_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pick_mul

/-- info: 'TDLean.PureReal.C.dsum_pick' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_pick

/-- info: 'TDLean.PureReal.C.muT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.muT

/-- info: 'TDLean.PureReal.C.dconv_mu' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dconv_mu

/-- info: 'TDLean.PureReal.C.dlt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dlt

/-- info: 'TDLean.PureReal.C.dconv_val' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dconv_val

/-- info: 'TDLean.PureReal.C.dconv_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dconv_eq

/-- info: 'TDLean.PureReal.C.rpowNeg_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpowNeg_zero

/-- info: 'TDLean.PureReal.C.norm_dlt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_dlt

/-- info: 'TDLean.PureReal.C.dconv_dbound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dconv_dbound

/-- info: 'TDLean.PureReal.C.dsum_dconv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_dconv

/-- info: 'TDLean.PureReal.C.dLim_dconv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_dconv

/-- info: 'TDLean.PureReal.C.norm_cxSym' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_cxSym

/-- info: 'TDLean.PureReal.C.muT_dbound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.muT_dbound

/-- info: 'TDLean.PureReal.C.muSer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.muSer

/-- info: 'TDLean.PureReal.C.zeta_muSer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_muSer

/-- info: 'TDLean.PureReal.C.zl_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zl_alg

/-- info: 'TDLean.PureReal.C.zl_alg1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zl_alg1

/-- info: 'TDLean.PureReal.C.zeta_lower_mu' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_lower_mu

/-- info: 'TDLean.PureReal.C.zK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zK

/-- info: 'TDLean.PureReal.C.zeta_lower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_lower
