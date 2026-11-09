/-
  TDLean.Audit.PureRealWave282 -- axiom guards for: PureReal H242 (CSideBox308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideBox308

/-! ### PureReal H242 (CSideBox308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.sbx_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sbx_q

/-- info: 'TDLean.PureReal.C.sbx_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sbx_one

/-- info: 'TDLean.PureReal.C.zcE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcE

/-- info: 'TDLean.PureReal.C.zcBoxN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcBoxN

/-- info: 'TDLean.PureReal.C.ZSegHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ZSegHalf

/-- info: 'TDLean.PureReal.C.zsegHalf308' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zsegHalf308

/-- info: 'TDLean.PureReal.C.zsegHalf344' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zsegHalf344

/-- info: 'TDLean.PureReal.C.zseg_low_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zseg_low_of
