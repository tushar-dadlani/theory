/-
  TDLean.Audit.ConstructiveWave369 -- axiom guards for: Constructive ladder -- W369: parts for the lower bound of zeta in the region.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaRegionB

/-! ### Constructive ladder -- W369: parts for the lower bound of zeta in the region

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.root_K_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_K_bounds

/-- info: 'TDLean.Constructive.Cx.big_okW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.big_okW

/-- info: 'TDLean.Constructive.Cx.K_zone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.K_zone

/-- info: 'TDLean.Constructive.Cx.point_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.point_W
