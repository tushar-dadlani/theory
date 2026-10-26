/-
  TDLean.Audit.ConstructiveWave452 -- axiom guards for: W452 (Hardy G3): moving the line up.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyShift

/-! ### W452 (Hardy G3): moving the line up

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.FHt_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FHt_hasDeriv

/-- info: 'TDLean.Constructive.Cx.hshift_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hshift_id

/-- info: 'TDLean.Constructive.Cx.FHt_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FHt_right

/-- info: 'TDLean.Constructive.Cx.FHt_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FHt_left

/-- info: 'TDLean.Constructive.Cx.hshift_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hshift_rect

