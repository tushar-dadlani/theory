/-
  TDLean.Audit.ConstructiveWave533 -- axiom guards for: Summing the dyadic series (Selberg D33).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDnum

/-! ### Summing the dyadic series (Selberg D33)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dyad_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dyad_geo

/-- info: 'TDLean.Constructive.Cx.dyad_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dyad_sum

/-- info: 'TDLean.Constructive.Cx.thR_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thR_split

/-- info: 'TDLean.Constructive.Cx.thU_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thU_nonneg

/-- info: 'TDLean.Constructive.Cx.thV_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thV_nonneg

/-- info: 'TDLean.Constructive.Cx.D_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_num

