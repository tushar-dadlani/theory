/-
  TDLean.Audit.ConstructiveWave1046 -- axiom guards for: geometric bounds for the Taylor coefficients (lc_xiA_bd, lc_cPhi_bd); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiCoef

/-! ### W1046

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lc_pq_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_pq_inv

/-- info: 'TDLean.Constructive.Cx.lc_pq_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_pq_mul

/-- info: 'TDLean.Constructive.Cx.lc_pw_fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_pw_fact

/-- info: 'TDLean.Constructive.Cx.lc_mom_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_mom_bd

/-- info: 'TDLean.Constructive.Cx.lc_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_re_le

/-- info: 'TDLean.Constructive.Cx.lc_sg_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_sg_abs

/-- info: 'TDLean.Constructive.Cx.lcB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcB

/-- info: 'TDLean.Constructive.Cx.lcG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcG

/-- info: 'TDLean.Constructive.Cx.lc_xiL_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_xiL_bd

/-- info: 'TDLean.Constructive.Cx.lcA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lcA

/-- info: 'TDLean.Constructive.Cx.lc_A_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_A_nonneg

/-- info: 'TDLean.Constructive.Cx.lc_B_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_B_nonneg

/-- info: 'TDLean.Constructive.Cx.lc_xiA_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_xiA_bd

/-- info: 'TDLean.Constructive.Cx.lc_bin_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_bin_cast

/-- info: 'TDLean.Constructive.Cx.lc_binom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_binom

/-- info: 'TDLean.Constructive.Cx.lc_cPhi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_cPhi_bd
