/-
  TDLean.Audit.ConstructiveWave446 -- axiom guards for: W446 vanishing climbs a vertical segment.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStripZero

/-! ### W446 vanishing climbs a vertical segment

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.seg_zero_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_zero_in

/-- info: 'TDLean.Constructive.Cx.vert_zero_disc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vert_zero_disc

/-- info: 'TDLean.Constructive.Cx.vert_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vert_zero

