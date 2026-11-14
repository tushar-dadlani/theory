/-
  TDLean.Audit.ConstructiveWave802 -- axiom guards for: the second derivative of Xi on the critical line, and under RH the Laguerre inequality Xi'^2 - Xi Xi'' >= Xi^2/192 in the real variable (a consequence of RH; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLaguerreT

/-! ### W802

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.RXdd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXdd

/-- info: 'TDLean.Constructive.Cx.RXdd_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXdd_respects

/-- info: 'TDLean.Constructive.Cx.im_lin_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_lin_le

/-- info: 'TDLean.Constructive.Cx.xddω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xddω

/-- info: 'TDLean.Constructive.Cx.RXd_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_deriv

/-- info: 'TDLean.Constructive.Cx.RXd_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_der

/-- info: 'TDLean.Constructive.Cx.rh_laguerre_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_laguerre_t
