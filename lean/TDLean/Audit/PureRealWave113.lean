/-
  TDLean.Audit.PureRealWave113 -- axiom guards for: H73: CTheta3.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTheta3

/-! ### H73: CTheta3

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.qt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qt

/-- info: 'TDLean.PureReal.C.qt_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qt_pt

/-- info: 'TDLean.PureReal.C.inv_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inv_lo

/-- info: 'TDLean.PureReal.C.cB_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cB_eqv

/-- info: 'TDLean.PureReal.C.exp_two_bounds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_two_bounds

/-- info: 'TDLean.PureReal.C.half_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.half_abs

/-- info: 'TDLean.PureReal.C.half_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.half_add

/-- info: 'TDLean.PureReal.C.qt_dbound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qt_dbound

/-- info: 'TDLean.PureReal.C.theta_u' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.theta_u
