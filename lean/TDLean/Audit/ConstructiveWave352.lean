/-
  TDLean.Audit.ConstructiveWave352 -- axiom guards for: Constructive ladder -- W352: EF11k, G'/G on the left edge.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFLeftEdge

/-! ### Constructive ladder -- W352: EF11k, G'/G on the left edge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.left_edge_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.left_edge_logd

/-- info: 'TDLean.Constructive.Cx.apart_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart_div
