/-
  TDLean.Audit.ConstructiveWave492 -- axiom guards for: P1 (Selberg): finite Schur, Gaussian on blocks.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPlanch1
import TDLean.Constructive.CxPlanch2

/-! ### P1 (Selberg): finite Schur, Gaussian on blocks

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.schur_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.schur_fin

/-- info: 'TDLean.Constructive.Cx.dist_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dist_sum_le

/-- info: 'TDLean.Constructive.Cx.geo_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geo_bound

/-- info: 'TDLean.Constructive.Cx.gblock_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gblock_pos

/-- info: 'TDLean.Constructive.Cx.gauss_int_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_int_le

