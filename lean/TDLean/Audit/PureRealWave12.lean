/-
  TDLean.Audit.PureRealWave12 -- axiom guards for: C4, cos^2 + sin^2 = 1 and the rotation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Rotation

/-! ### C4, cos^2 + sin^2 = 1 and the rotation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.HasDerivOnR.add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.add

/-- info: 'TDLean.PureReal.rB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.rB

/-- info: 'TDLean.PureReal.nle_two_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nle_two_mul

/-- info: 'TDLean.PureReal.R.abs_add_mq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_add_mq

/-- info: 'TDLean.PureReal.R.cos_rB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_rB

/-- info: 'TDLean.PureReal.R.sin_rB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_rB

/-- info: 'TDLean.PureReal.R.cs2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cs2

/-- info: 'TDLean.PureReal.R.cs2_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cs2_respects

/-- info: 'TDLean.PureReal.R.cs2_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cs2_deriv

/-- info: 'TDLean.PureReal.R.cos_sq_add_sin_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_sq_add_sin_sq

/-- info: 'TDLean.PureReal.C.rot' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot

/-- info: 'TDLean.PureReal.C.rot_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_respects

/-- info: 'TDLean.PureReal.C.rot_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_zero

/-- info: 'TDLean.PureReal.C.normSq_rot' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_rot

/-- info: 'TDLean.PureReal.C.rot_mul_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_mul_conj

/-- info: 'TDLean.PureReal.C.I_mul_rot' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.I_mul_rot

/-- info: 'TDLean.PureReal.C.rot_flow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_flow
