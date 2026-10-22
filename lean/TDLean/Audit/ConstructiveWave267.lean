/-
  TDLean.Audit.ConstructiveWave267 -- axiom guards for: Constructive ladder --
  one step of the non-vanishing chain for xi

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiStep

/-- info: 'TDLean.Constructive.Cx.sN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sN

/-- info: 'TDLean.Constructive.Cx.sKx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sKx

/-- info: 'TDLean.Constructive.Cx.sPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sPt

/-- info: 'TDLean.Constructive.Cx.sLev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sLev

/-- info: 'TDLean.Constructive.Cx.kprod_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kprod_ge

/-- info: 'TDLean.Constructive.Cx.sub_kη' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub_kη

/-- info: 'TDLean.Constructive.Cx.norm_kη_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_kη_le

/-- info: 'TDLean.Constructive.Cx.norm_sη' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_sη

/-- info: 'TDLean.Constructive.Cx.sHh_ge_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sHh_ge_n

/-- info: 'TDLean.Constructive.Cx.sHh_ge_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sHh_ge_T

/-- info: 'TDLean.Constructive.Cx.k_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k_mul_le

/-- info: 'TDLean.Constructive.Cx.xi_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_step
