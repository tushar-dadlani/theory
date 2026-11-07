/-
  TDLean.Audit.PureRealWave123 -- axiom guards for: H83: CBeta2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CBeta2

/-! ### H83: CBeta2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.locuc_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.locuc_const

/-- info: 'TDLean.PureReal.C.aT_locuc0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.aT_locuc0

/-- info: 'TDLean.PureReal.C.aTω' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.aTω

/-- info: 'TDLean.PureReal.C.aT_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.aT_locuc

/-- info: 'TDLean.PureReal.C.pwω' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pwω

/-- info: 'TDLean.PureReal.C.pw_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pw_locuc

/-- info: 'TDLean.PureReal.C.bI_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bI_locuc

/-- info: 'TDLean.PureReal.C.bI_rdecay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bI_rdecay

/-- info: 'TDLean.PureReal.C.Bt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Bt

/-- info: 'TDLean.PureReal.C.Bt_rec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Bt_rec

/-- info: 'TDLean.PureReal.C.Bt_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Bt_zero

/-- info: 'TDLean.PureReal.C.fact_mul_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.fact_mul_eqv

/-- info: 'TDLean.PureReal.C.Pc_rec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Pc_rec

/-- info: 'TDLean.PureReal.C.Bt_closed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Bt_closed
