/-
  TDLean.Audit.ConstructiveWave696 -- axiom guards for: an upper bound for the theta integral of Turing's
  criterion, and its instance on [50, 100] (W696).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTheta100

/-! ### `Cx.theta_int_up`, `Cx.theta100` (W696)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lpiL_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpiL_le

/-- info: 'TDLean.Constructive.Cx.theta_up_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_up_pt

/-- info: 'TDLean.Constructive.Cx.R.integral_th' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.integral_th

/-- info: 'TDLean.Constructive.Cx.theta_int_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_int_up

/-- info: 'TDLean.Constructive.Cx.thChk100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thChk100

/-- info: 'TDLean.Constructive.Cx.thSum100' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thSum100

/-- info: 'TDLean.Constructive.Cx.theta100' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta100
