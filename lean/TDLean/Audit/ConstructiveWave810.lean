/-
  TDLean.Audit.ConstructiveWave810 -- axiom guards for: the truncated cut of Θ: ZCutT, and the bracket ½ ≤ Θ_{2T} ≤ 1 − δ(2T) (theta_bracket), both sides unconditional; follow-up 6e (c)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaBracket

/-! ### W810

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ZCutT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZCutT

/-- info: 'TDLean.Constructive.Cx.rho15_im_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho15_im_le

/-- info: 'TDLean.Constructive.Cx.zcutT_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcutT_quarter

/-- info: 'TDLean.Constructive.Cx.tb_dzeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_dzeta

/-- info: 'TDLean.Constructive.Cx.tb_PZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_PZ

/-- info: 'TDLean.Constructive.Cx.tb_rearr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_rearr

/-- info: 'TDLean.Constructive.Cx.tb_q_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_q_re

/-- info: 'TDLean.Constructive.Cx.tb_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_quarter

/-- info: 'TDLean.Constructive.Cx.tb_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_far

/-- info: 'TDLean.Constructive.Cx.Xi_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_half

/-- info: 'TDLean.Constructive.Cx.tb_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tb_near

/-- info: 'TDLean.Constructive.Cx.zcutT_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcutT_upper

/-- info: 'TDLean.Constructive.Cx.theta_bracket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_bracket
