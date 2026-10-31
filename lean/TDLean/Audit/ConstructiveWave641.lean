/-
  TDLean.Audit.ConstructiveWave641 -- axiom guards for: the phase of G on the critical line is the Riemann-Siegel theta (W641).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaBridge

/-! ### Theta = theta(2t) + pi/2 (W641)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Sx_rhoA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Sx_rhoA

/-- info: 'TDLean.Constructive.Cx.theta_br_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_br_alg

/-- info: 'TDLean.Constructive.Cx.theta_bridge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_bridge

/-- info: 'TDLean.Constructive.Cx.theta_int_bridge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_int_bridge
