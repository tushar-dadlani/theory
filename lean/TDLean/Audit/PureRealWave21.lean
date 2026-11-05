/-
  TDLean.Audit.PureRealWave21 -- axiom guards for: D2c, pi, the half and full turns, and the brackets of the certificates.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PiDef

/-! ### D2c, pi, the half and full turns, and the brackets of the certificates

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pi

/-- info: 'TDLean.PureReal.R.twoPi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.twoPi

/-- info: 'TDLean.PureReal.sq_zero_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sq_zero_of

/-- info: 'TDLean.PureReal.R.cos_pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_pi

/-- info: 'TDLean.PureReal.R.sin_pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_pi

/-- info: 'TDLean.PureReal.C.rot_pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_pi

/-- info: 'TDLean.PureReal.C.rot_twoPi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_twoPi

/-- info: 'TDLean.PureReal.C.rot_period' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_period

/-- info: 'TDLean.PureReal.R.cos_period' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_period

/-- info: 'TDLean.PureReal.R.sin_period' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_period

/-- info: 'TDLean.PureReal.qpiL2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qpiL2

/-- info: 'TDLean.PureReal.qpiU2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.qpiU2

/-- info: 'TDLean.PureReal.PiT.z_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.z_lo

/-- info: 'TDLean.PureReal.PiT.z_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.PiT.z_hi

/-- info: 'TDLean.PureReal.R.twoPi_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.twoPi_lo

/-- info: 'TDLean.PureReal.R.twoPi_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.twoPi_hi
