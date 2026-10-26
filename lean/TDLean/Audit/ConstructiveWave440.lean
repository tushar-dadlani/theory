/-
  TDLean.Audit.ConstructiveWave440 -- axiom guards for: W440 pointwise to uniform near a point.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHurHolo

/-! ### W440 pointwise to uniform near a point

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hm_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hm_mod

/-- info: 'TDLean.Constructive.Cx.hm_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hm_good

/-- info: 'TDLean.Constructive.Cx.hurM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hurM

/-- info: 'TDLean.Constructive.Cx.close_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.close_lo

/-- info: 'TDLean.Constructive.Cx.far_coord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_coord

/-- info: 'TDLean.Constructive.Cx.holo_dich' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_dich

