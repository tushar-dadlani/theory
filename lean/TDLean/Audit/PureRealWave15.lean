/-
  TDLean.Audit.PureRealWave15 -- axiom guards for: C7, the addition law of the rotation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.RotAdd

/-! ### C7, the addition law of the rotation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.HasDerivOnR.shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.HasDerivOnR.shift

/-- info: 'TDLean.PureReal.RotT.Bc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.Bc

/-- info: 'TDLean.PureReal.RotT.le_sum3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.le_sum3

/-- info: 'TDLean.PureReal.RotT.bnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.bnd

/-- info: 'TDLean.PureReal.RotT.abs_add_K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.abs_add_K

/-- info: 'TDLean.PureReal.RotT.abs_add2_K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.abs_add2_K

/-- info: 'TDLean.PureReal.RotT.nsin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.nsin

/-- info: 'TDLean.PureReal.RotT.ncos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.ncos

/-- info: 'TDLean.PureReal.RotT.nsin_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.nsin_eqv

/-- info: 'TDLean.PureReal.RotT.ncos_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.ncos_eqv

/-- info: 'TDLean.PureReal.RotT.P' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.P

/-- info: 'TDLean.PureReal.RotT.Qf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.Qf

/-- info: 'TDLean.PureReal.RotT.add_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.add_resp

/-- info: 'TDLean.PureReal.RotT.P_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.P_respects

/-- info: 'TDLean.PureReal.RotT.Q_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.Q_respects

/-- info: 'TDLean.PureReal.RotT.P_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.P_deriv

/-- info: 'TDLean.PureReal.RotT.Q_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.Q_deriv

/-- info: 'TDLean.PureReal.RotT.const_at' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.const_at

/-- info: 'TDLean.PureReal.RotT.zero_add_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.zero_add_eqv

/-- info: 'TDLean.PureReal.RotT.P_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.P_zero

/-- info: 'TDLean.PureReal.RotT.Q_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.Q_zero

/-- info: 'TDLean.PureReal.RotT.P_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.P_const

/-- info: 'TDLean.PureReal.RotT.Q_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RotT.Q_const

/-- info: 'TDLean.PureReal.R.cos_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_add

/-- info: 'TDLean.PureReal.R.sin_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_add

/-- info: 'TDLean.PureReal.C.rot_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_add
