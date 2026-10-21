/-
  TDLean.Audit.ConstructiveWave250 -- axiom guards for: Constructive ladder --
  partial summation under a Mertens bound

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMertensSeries

/-- info: 'TDLean.Constructive.Cx.rpow_mul_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_mul_eqv

/-- info: 'TDLean.Constructive.Cx.rpow_one_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_one_eqv

/-- info: 'TDLean.Constructive.Cx.delT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delT

/-- info: 'TDLean.Constructive.Cx.I1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I1_alg

/-- info: 'TDLean.Constructive.Cx.delT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delT_eq

/-- info: 'TDLean.Constructive.Cx.norm_wgap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_wgap

/-- info: 'TDLean.Constructive.Cx.norm_phi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_phi_le

/-- info: 'TDLean.Constructive.Cx.delT_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delT_bound

/-- info: 'TDLean.Constructive.Cx.vT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vT

/-- info: 'TDLean.Constructive.Cx.vT_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vT_bound

/-- info: 'TDLean.Constructive.Cx.vT_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vT_dbound

/-- info: 'TDLean.Constructive.Cx.mSer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mSer

/-- info: 'TDLean.Constructive.Cx.I2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I2_alg

/-- info: 'TDLean.Constructive.Cx.abel_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abel_mu

/-- info: 'TDLean.Constructive.Cx.bdry_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdry_small

/-- info: 'TDLean.Constructive.Cx.v3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.v3_alg

/-- info: 'TDLean.Constructive.Cx.mSer_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mSer_eq

/-- info: 'TDLean.Constructive.Cx.zeta_mSer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_mSer
