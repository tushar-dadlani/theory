/-
  TDLean.Audit.ConstructiveWave447 -- axiom guards for: W447 (Hardy H2c): complex theta transformation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaE

/-! ### W447 (Hardy H2c): complex theta transformation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psiT_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiT_hasDeriv

/-- info: 'TDLean.Constructive.Cx.ET_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ET_hasDeriv

/-- info: 'TDLean.Constructive.Cx.DT_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DT_hasDeriv

/-- info: 'TDLean.Constructive.Cx.DT_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DT_real

/-- info: 'TDLean.Constructive.Cx.theta_cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_cx

