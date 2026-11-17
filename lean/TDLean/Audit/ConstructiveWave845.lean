/-
  TDLean.Audit.ConstructiveWave845 -- axiom guards for: integer polynomials and their evaluation (zpEv, zpEv_eq_of_chk); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZPoly

/-! ### W845

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zpc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpc

/-- info: 'TDLean.Constructive.Cx.zpAdd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpAdd

/-- info: 'TDLean.Constructive.Cx.zpNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpNeg

/-- info: 'TDLean.Constructive.Cx.zpScale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpScale

/-- info: 'TDLean.Constructive.Cx.zpMul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpMul

/-- info: 'TDLean.Constructive.Cx.zpPow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpPow

/-- info: 'TDLean.Constructive.Cx.zpZero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpZero

/-- info: 'TDLean.Constructive.Cx.zpEq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEq

/-- info: 'TDLean.Constructive.Cx.zpEv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEv

/-- info: 'TDLean.Constructive.Cx.zp_I0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_I0

/-- info: 'TDLean.Constructive.Cx.zp_I0r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_I0r

/-- info: 'TDLean.Constructive.Cx.zp_Iadd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_Iadd

/-- info: 'TDLean.Constructive.Cx.zp_Ineg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_Ineg

/-- info: 'TDLean.Constructive.Cx.zp_Iscale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_Iscale

/-- info: 'TDLean.Constructive.Cx.zp_Imul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_Imul

/-- info: 'TDLean.Constructive.Cx.zp_Izero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_Izero

/-- info: 'TDLean.Constructive.Cx.zp_Isub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zp_Isub

/-- info: 'TDLean.Constructive.Cx.zpc_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpc_add

/-- info: 'TDLean.Constructive.Cx.zpc_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpc_neg

/-- info: 'TDLean.Constructive.Cx.zpc_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpc_mul

/-- info: 'TDLean.Constructive.Cx.zpc_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpc_zero

/-- info: 'TDLean.Constructive.Cx.ofR_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_resp

/-- info: 'TDLean.Constructive.Cx.zpEv_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEv_add

/-- info: 'TDLean.Constructive.Cx.zpEv_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEv_neg

/-- info: 'TDLean.Constructive.Cx.zpEv_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEv_scale

/-- info: 'TDLean.Constructive.Cx.zpEv_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEv_mul

/-- info: 'TDLean.Constructive.Cx.zpEv_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEv_pow

/-- info: 'TDLean.Constructive.Cx.zpEv_of_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEv_of_zero

/-- info: 'TDLean.Constructive.Cx.zpEv_eq_of_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zpEv_eq_of_chk
