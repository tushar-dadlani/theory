/-
  TDLean.Audit.PureRealWave114 -- axiom guards for: H74: CFE1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CFE1

/-! ### H74: CFE1

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.rpos_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpos_respects

/-- info: 'TDLean.PureReal.R.half_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.half_two

/-- info: 'TDLean.PureReal.R.le_rpos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_rpos

/-- info: 'TDLean.PureReal.R.rpos_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpos_abs

/-- info: 'TDLean.PureReal.R.abs_abs_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_abs_sub

/-- info: 'TDLean.PureReal.R.rpos_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpos_lip

/-- info: 'TDLean.PureReal.C.locuc_rpos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.locuc_rpos

/-- info: 'TDLean.PureReal.C.RPB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.RPB

/-- info: 'TDLean.PureReal.C.rpos_ge0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpos_ge0

/-- info: 'TDLean.PureReal.C.rpb_dbound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpb_dbound

/-- info: 'TDLean.PureReal.C.tsumR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tsumR

/-- info: 'TDLean.PureReal.C.rpb_at' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpb_at

/-- info: 'TDLean.PureReal.C.tsumR_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tsumR_tail

/-- info: 'TDLean.PureReal.C.rdecay_tsumR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rdecay_tsumR

/-- info: 'TDLean.PureReal.C.locuc_tsumR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.locuc_tsumR

/-- info: 'TDLean.PureReal.C.thTc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thTc

/-- info: 'TDLean.PureReal.C.thKR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thKR

/-- info: 'TDLean.PureReal.C.thTc_rpb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thTc_rpb

/-- info: 'TDLean.PureReal.C.thTc_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thTc_locuc

/-- info: 'TDLean.PureReal.C.Gv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Gv

/-- info: 'TDLean.PureReal.C.Gvω' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Gvω

/-- info: 'TDLean.PureReal.C.Gv_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Gv_locuc

/-- info: 'TDLean.PureReal.C.Gv_rdecay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Gv_rdecay
