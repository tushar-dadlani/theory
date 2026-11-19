/-
  TDLean.Audit.ConstructiveWave816 -- axiom guards for: the weighted argument principle: ∮ h·F′/F = 2πi Σ h(zᵢ) for a holomorphic weight h (windh_exact, windh_exact_xi); Move 7 stage 1

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindWeight

/-! ### W816

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wFh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wFh

/-- info: 'TDLean.Constructive.Cx.ucs_wFh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_wFh

/-- info: 'TDLean.Constructive.Cx.windh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh

/-- info: 'TDLean.Constructive.Cx.windh_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_congr

/-- info: 'TDLean.Constructive.Cx.windh_mod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_mod

/-- info: 'TDLean.Constructive.Cx.windh_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_mul

/-- info: 'TDLean.Constructive.Cx.ww_subc_der_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ww_subc_der_alg

/-- info: 'TDLean.Constructive.Cx.ww_subc_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ww_subc_sub_alg

/-- info: 'TDLean.Constructive.Cx.HoloR.subcW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.subcW

/-- info: 'TDLean.Constructive.Cx.lin_h_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_h_alg

/-- info: 'TDLean.Constructive.Cx.q_quarter_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_quarter_le

/-- info: 'TDLean.Constructive.Cx.zs_in_rB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zs_in_rB

/-- info: 'TDLean.Constructive.Cx.hsubB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hsubB

/-- info: 'TDLean.Constructive.Cx.Qh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Qh

/-- info: 'TDLean.Constructive.Cx.windh_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_lin

/-- info: 'TDLean.Constructive.Cx.momh_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.momh_hasDeriv

/-- info: 'TDLean.Constructive.Cx.windh_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_zero

/-- info: 'TDLean.Constructive.Cx.windh_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_div

/-- info: 'TDLean.Constructive.Cx.sumW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumW

/-- info: 'TDLean.Constructive.Cx.sq_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_mono

/-- info: 'TDLean.Constructive.Cx.windh_iter2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_iter2

/-- info: 'TDLean.Constructive.Cx.windh_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_exact

/-- info: 'TDLean.Constructive.Cx.holoOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holoOne

/-- info: 'TDLean.Constructive.Cx.windh_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_one

/-- info: 'TDLean.Constructive.Cx.holoLin0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holoLin0

/-- info: 'TDLean.Constructive.Cx.windh_lin0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_lin0

/-- info: 'TDLean.Constructive.Cx.windh_exact_xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windh_exact_xi
