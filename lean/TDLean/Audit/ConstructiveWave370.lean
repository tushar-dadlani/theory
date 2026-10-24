/-
  TDLean.Audit.ConstructiveWave370 -- axiom guards for: Constructive ladder -- W370: |zeta| >> 1/log T on sigma >= 1 - c/log T.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaRegion

/-! ### Constructive ladder -- W370: |zeta| >> 1/log T on sigma >= 1 - c/log T

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_region_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_region_gen

/-- info: 'TDLean.Constructive.Cx.pointW_conds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pointW_conds

/-- info: 'TDLean.Constructive.Cx.low_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.low_chain
