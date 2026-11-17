/-
  TDLean.Audit.PureRealWave464 -- axiom guards for: PureReal (CZCert308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CZCert308

/-! ### PureReal (CZCert308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.zc_and' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zc_and

/-- info: 'TDLean.PureReal.C.zc_and_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zc_and_false

/-- info: 'TDLean.PureReal.C.closeB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.closeB

/-- info: 'TDLean.PureReal.C.closeB_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.closeB_true

/-- info: 'TDLean.PureReal.C.closeB_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.closeB_false

/-- info: 'TDLean.PureReal.C.zc_db_ball' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zc_db_ball

/-- info: 'TDLean.PureReal.C.zc_center' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zc_center

/-- info: 'TDLean.PureReal.C.one_le_XB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_le_XB

/-- info: 'TDLean.PureReal.C.xiCB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xiCB

/-- info: 'TDLean.PureReal.C.xiCB_true' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xiCB_true

/-- info: 'TDLean.PureReal.C.xiCB_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xiCB_false

/-- info: 'TDLean.PureReal.C.ZData' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ZData

/-- info: 'TDLean.PureReal.C.zcertChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcertChk

/-- info: 'TDLean.PureReal.C.zzdzce_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zzdzce_re1

/-- info: 'TDLean.PureReal.C.zc_re_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zc_re_lo

/-- info: 'TDLean.PureReal.C.zcert_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcert_sound
