/-
  TDLean.Audit.ConstructiveWave689 -- axiom guards for: the Jensen route with Blaschke factors at height T,
  K₁ = 75, K₀ = 449 (W689).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringDec

/-! ### `Cx.holo_pt_exact4B`, `Cx.zjensen_ptB`, `Cx.zeta_int_loB`, `Cx.zKJ_specB`, `Cx.turing_certify_dec0` (W689)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hlam_okB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hlam_okB

/-- info: 'TDLean.Constructive.Cx.holo_pt_exact4B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_pt_exact4B

/-- info: 'TDLean.Constructive.Cx.zL_hNB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zL_hNB

/-- info: 'TDLean.Constructive.Cx.zjensen_ptB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zjensen_ptB

/-- info: 'TDLean.Constructive.Cx.exp2_ge7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp2_ge7

/-- info: 'TDLean.Constructive.Cx.hk'_okB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hk'_okB

/-- info: 'TDLean.Constructive.Cx.zeta_int_loB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_int_loB

/-- info: 'TDLean.Constructive.Cx.zL1B_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zL1B_le

/-- info: 'TDLean.Constructive.Cx.kj_smallB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kj_smallB

/-- info: 'TDLean.Constructive.Cx.zKJ_specB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKJ_specB

/-- info: 'TDLean.Constructive.Cx.zeta_logint_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_dec0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dec0
