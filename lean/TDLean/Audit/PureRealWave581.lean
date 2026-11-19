/-
  TDLean.Audit.PureRealWave581 -- axiom guards for: the last step of Manin's proof of Hasse's bound; move 12.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PHasseQuad

/-! ### the last step of Manin's proof of Hasse's bound; move 12

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Hasse.parity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.parity

/-- info: 'TDLean.PureReal.Hasse.pron_even' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.pron_even

/-- info: 'TDLean.PureReal.Hasse.le_cancel_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.le_cancel_left

/-- info: 'TDLean.PureReal.Hasse.quad_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.quad_le

/-- info: 'TDLean.PureReal.Hasse.half_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.half_le

/-- info: 'TDLean.PureReal.Hasse.quad_le_odd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Hasse.quad_le_odd
