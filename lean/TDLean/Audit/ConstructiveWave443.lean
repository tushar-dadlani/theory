/-
  TDLean.Audit.ConstructiveWave443 -- axiom guards for: W443 holomorphic pointwise to uniform library.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHoloUniform

/-! ### W443 holomorphic pointwise to uniform library

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.holo_alt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_alt

/-- info: 'TDLean.Constructive.Cx.holo_near_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_near_zero

/-- info: 'TDLean.Constructive.Cx.holo_local' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_local

/-- info: 'TDLean.Constructive.Cx.holo_rect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_rect

