/-
  TDLean.Audit.ConstructiveWave373 -- axiom guards for: Constructive ladder -- W373: the region sigma >= 1 - c/log T as a Newman region.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxURegion

/-! ### Constructive ladder -- W373: the region sigma >= 1 - c/log T as a Newman region

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.urg_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.urg_apart

/-- info: 'TDLean.Constructive.Cx.urg_apart_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.urg_apart_pos

/-- info: 'TDLean.Constructive.Cx.G_conj_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.G_conj_norm
