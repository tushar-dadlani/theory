/-
  TDLean.Audit.PureRealWave284 -- axiom guards for: PureReal H244 (CSideBoxL).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideBoxL

/-! ### PureReal H244 (CSideBoxL)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.sbxL_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sbxL_q

/-- info: 'TDLean.PureReal.C.sbxL_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sbxL_one

/-- info: 'TDLean.PureReal.C.zcEL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcEL

/-- info: 'TDLean.PureReal.C.zcBoxNL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcBoxNL
