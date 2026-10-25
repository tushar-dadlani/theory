/-
  TDLean.Audit.ConstructiveWave372 -- axiom guards for: Constructive ladder -- W372: |zeta| >> 1/log T on the region, at every height.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaRegionW

/-! ### Constructive ladder -- W372: |zeta| >> 1/log T on the region, at every height

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_region_gen_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_region_gen_w

/-- info: 'TDLean.Constructive.Cx.root_K_bounds_w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_K_bounds_w
