/-
  TDLean.Audit.ConstructiveWave820 -- axiom guards for: the residue of e^{cz}/z⁴: ∮ e^{cz}K⁴ = 2πi·c³/6 (resid4); Move 7 stage 2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxResid4

/-! ### W820

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rstl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rstl

/-- info: 'TDLean.Constructive.Cx.rssh1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rssh1

/-- info: 'TDLean.Constructive.Cx.rshd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rshd

/-- info: 'TDLean.Constructive.Cx.tm1_succ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm1_succ_le

/-- info: 'TDLean.Constructive.Cx.expC_rstl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expC_rstl

/-- info: 'TDLean.Constructive.Cx.zero_coef_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_coef_bd

/-- info: 'TDLean.Constructive.Cx.expC_rssh1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expC_rssh1

/-- info: 'TDLean.Constructive.Cx.expC_rshd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expC_rshd

/-- info: 'TDLean.Constructive.Cx.rs1_base_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs1_base_alg

/-- info: 'TDLean.Constructive.Cx.rs1_step_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs1_step_alg

/-- info: 'TDLean.Constructive.Cx.psumN_rssh1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_rssh1

/-- info: 'TDLean.Constructive.Cx.rs_shift1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_shift1

/-- info: 'TDLean.Constructive.Cx.psumN_rshd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_rshd

/-- info: 'TDLean.Constructive.Cx.rs_coef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_coef

/-- info: 'TDLean.Constructive.Cx.rs_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_head

/-- info: 'TDLean.Constructive.Cx.rsS3c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS3c

/-- info: 'TDLean.Constructive.Cx.rsS3_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS3_exp

/-- info: 'TDLean.Constructive.Cx.rsS3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS3

/-- info: 'TDLean.Constructive.Cx.rsS3Ent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS3Ent

/-- info: 'TDLean.Constructive.Cx.rs_exp3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rs_exp3

/-- info: 'TDLean.Constructive.Cx.rsS3_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsS3_zero

/-- info: 'TDLean.Constructive.Cx.res_pt_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.res_pt_alg

/-- info: 'TDLean.Constructive.Cx.res_one_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.res_one_alg

/-- info: 'TDLean.Constructive.Cx.norm_ofR0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofR0

/-- info: 'TDLean.Constructive.Cx.rsF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rsF

/-- info: 'TDLean.Constructive.Cx.res_fin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.res_fin_alg

/-- info: 'TDLean.Constructive.Cx.resid4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.resid4
