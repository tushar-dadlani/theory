/-
  TDLean.Audit.ConstructiveWave448 -- axiom guards for: W448 (Hardy R4): theta near i.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaI

/-! ### W448 (Hardy R4): theta near i

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.split_eo' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.split_eo

/-- info: 'TDLean.Constructive.Cx.expI_lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expI_lam

/-- info: 'TDLean.Constructive.Cx.theta_shiftI' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_shiftI

/-- info: 'TDLean.Constructive.Cx.theta_nearI_alg' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_nearI_alg

/-- info: 'TDLean.Constructive.Cx.theta_nearI' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_nearI

