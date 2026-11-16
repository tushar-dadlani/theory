/-
  TDLean.Audit.PureRealWave316 -- axiom guards for: PureReal H269 (CThetaRS308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CThetaRS308

/-! ### PureReal H269 (CThetaRS308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.arctan_nonneg_onT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_nonneg_onT

/-- info: 'TDLean.PureReal.R.arctan_nonnegT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_nonnegT

/-- info: 'TDLean.PureReal.R.arctan_add_algT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.arctan_add_algT

/-- info: 'TDLean.PureReal.C.thrs_u_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thrs_u_nonneg

/-- info: 'TDLean.PureReal.C.wl_im_comp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wl_im_comp

/-- info: 'TDLean.PureReal.C.thetaRS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thetaRS

/-- info: 'TDLean.PureReal.C.thetaRS_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thetaRS_box

/-- info: 'TDLean.PureReal.C.theta0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.theta0

/-- info: 'TDLean.PureReal.C.thetaRS_closed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thetaRS_closed

/-- info: 'TDLean.PureReal.C.thetaRS_rho_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.thetaRS_rho_bd
