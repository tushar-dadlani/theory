/-
  TDLean.Audit.ConstructiveWave248 -- axiom guards for: Constructive ladder --
  N(T) with an explicit O(log T) error

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNTLogT

/-- info: 'TDLean.Constructive.Cx.log2_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log2_le_of_lt

/-- info: 'TDLean.Constructive.Cx.log2_polyB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log2_polyB

/-- info: 'TDLean.Constructive.Cx.pb_ntK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_ntK

/-- info: 'TDLean.Constructive.Cx.pb_ST' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_ST

/-- info: 'TDLean.Constructive.Cx.pb_zN02' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_zN02

/-- info: 'TDLean.Constructive.Cx.pb_cT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_cT

/-- info: 'TDLean.Constructive.Cx.pb_zBS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_zBS

/-- info: 'TDLean.Constructive.Cx.pb_zDc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_zDc

/-- info: 'TDLean.Constructive.Cx.pb_zLgArg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pb_zLgArg

/-- info: 'TDLean.Constructive.Cx.zLg_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zLg_bound

/-- info: 'TDLean.Constructive.Cx.nErr_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nErr_eq

/-- info: 'TDLean.Constructive.Cx.pi2_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi2_le4

/-- info: 'TDLean.Constructive.Cx.nErrP_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nErrP_le

/-- info: 'TDLean.Constructive.Cx.arith_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arith_logT

/-- info: 'TDLean.Constructive.Cx.N_T_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.N_T_logT
