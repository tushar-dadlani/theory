/-
  TDLean.Audit.ConstructiveWave179 -- axiom guards for: Constructive ladder --
  the winding number of a function along a rectangle: total integrand and integrality from the boundary

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindF

/-- info: 'TDLean.Constructive.Cx.pbox_of_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox_of_norm

/-- info: 'TDLean.Constructive.Cx.ucs_kernF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_kernF

/-- info: 'TDLean.Constructive.Cx.HoloR.ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.ucs

/-- info: 'TDLean.Constructive.Cx.kern0_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern0_inv

/-- info: 'TDLean.Constructive.Cx.wfside_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfside_h

/-- info: 'TDLean.Constructive.Cx.wfside_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfside_v

/-- info: 'TDLean.Constructive.Cx.windI_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windI_int
