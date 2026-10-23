/-
  TDLean.Audit.ConstructiveWave306 -- axiom guards for: Constructive ladder -- W306: explicit formula EF4, the box formula for a logarithmic derivative.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFLogd

/-! ### Constructive ladder -- W306: explicit formula EF4, the box formula for a logarithmic derivative

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.logd_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_norm

/-- info: 'TDLean.Constructive.Cx.clamp_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clamp_near

/-- info: 'TDLean.Constructive.Cx.sep_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sep_class

/-- info: 'TDLean.Constructive.Cx.dsq_of_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsq_of_far

/-- info: 'TDLean.Constructive.Cx.sep_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sep_q

/-- info: 'TDLean.Constructive.Cx.box_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_logd

