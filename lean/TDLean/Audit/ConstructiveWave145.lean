/-
  TDLean.Audit.ConstructiveWave145 -- axiom guards for: Constructive ladder --
  the identity principle on a disk.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIdentity

/-- info: 'TDLean.Constructive.Cx.id_term_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.id_term_alg

/-- info: 'TDLean.Constructive.Cx.id_cp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.id_cp_alg

/-- info: 'TDLean.Constructive.Cx.id_fs_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.id_fs_alg

/-- info: 'TDLean.Constructive.Cx.esum_pick' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_pick

/-- info: 'TDLean.Constructive.Cx.circ_series' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circ_series

/-- info: 'TDLean.Constructive.Cx.circ_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circ_int

/-- info: 'TDLean.Constructive.Cx.norm_cpath_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_cpath_sub

/-- info: 'TDLean.Constructive.Cx.norm_fc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_fc_le

/-- info: 'TDLean.Constructive.Cx.tsum_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_small

/-- info: 'TDLean.Constructive.Cx.coef_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coef_small

/-- info: 'TDLean.Constructive.Cx.small_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.small_bound

/-- info: 'TDLean.Constructive.Cx.esum_zero'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_zero'

/-- info: 'TDLean.Constructive.Cx.coef_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coef_zero

/-- info: 'TDLean.Constructive.Cx.ident_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ident_zero
