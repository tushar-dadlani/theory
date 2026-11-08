/-
  TDLean.Audit.PureRealWave245 -- axiom guards for: PureReal H205 (CStirPre308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CStirPre308

/-! ### PureReal H205 (CStirPre308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.im_sq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.im_sq_le

/-- info: 'TDLean.PureReal.C.normSq_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_one

/-- info: 'TDLean.PureReal.C.R.le_of_sq_le_ge1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.le_of_sq_le_ge1

/-- info: 'TDLean.PureReal.C.ivs_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ivs_algL

/-- info: 'TDLean.PureReal.C.ivs_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ivs_algR

/-- info: 'TDLean.PureReal.C.ivs_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ivs_alg

/-- info: 'TDLean.PureReal.C.inv_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_sub

/-- info: 'TDLean.PureReal.C.uci_inv_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_inv_q

/-- info: 'TDLean.PureReal.C.uci_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_inv

/-- info: 'TDLean.PureReal.C.udr_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.udr_re1

/-- info: 'TDLean.PureReal.C.udr_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.udr_q

/-- info: 'TDLean.PureReal.C.uci_of_derivRM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_of_derivRM

/-- info: 'TDLean.PureReal.C.intI_re_monoM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_re_monoM
