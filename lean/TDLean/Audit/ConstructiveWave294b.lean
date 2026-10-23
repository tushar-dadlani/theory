/-
  TDLean.Audit.ConstructiveWave294b -- axiom guards for: Constructive ladder -- W294b-d: the model of G at any point, the zone facts, exclusion in the box, the size of the root sum.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFExcl
import TDLean.Constructive.CxZFModelG
import TDLean.Constructive.CxZFZone

/-! ### Constructive ladder -- W294b-d: the model of G at any point, the zone facts, exclusion in the box, the size of the root sum

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ca_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ca_alg

/-- info: 'TDLean.Constructive.Cx.zm_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zm_G

/-- info: 'TDLean.Constructive.Cx.abs_sub_le_Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_sub_le_Q

/-- info: 'TDLean.Constructive.Cx.coord_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coord_lo

/-- info: 'TDLean.Constructive.Cx.coord_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coord_hi

/-- info: 'TDLean.Constructive.Cx.zone_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zone_of

/-- info: 'TDLean.Constructive.Cx.excl_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.excl_G

/-- info: 'TDLean.Constructive.Cx.excl_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.excl_at

/-- info: 'TDLean.Constructive.Cx.norm_ge_of_dsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ge_of_dsq

/-- info: 'TDLean.Constructive.Cx.qinv_invSucc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qinv_invSucc

/-- info: 'TDLean.Constructive.Cx.wsum_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_norm_le

