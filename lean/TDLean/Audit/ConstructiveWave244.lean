/-
  TDLean.Audit.ConstructiveWave244 -- axiom guards for: Constructive ladder --
  Gamma bounded below from Stirling

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamLow

/-- info: 'TDLean.Constructive.Cx.R.neg_abs_le_self'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.neg_abs_le_self'

/-- info: 'TDLean.Constructive.Cx.gpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpt

/-- info: 'TDLean.Constructive.Cx.gpt_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpt_re

/-- info: 'TDLean.Constructive.Cx.gpt_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpt_im

/-- info: 'TDLean.Constructive.Cx.gpt_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpt_norm_le

/-- info: 'TDLean.Constructive.Cx.gpt_norm_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpt_norm_ge

/-- info: 'TDLean.Constructive.Cx.gpt_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpt_re_ge

/-- info: 'TDLean.Constructive.Cx.gpt_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gpt_normSq

/-- info: 'TDLean.Constructive.Cx.R.one_le_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.one_le_mul

/-- info: 'TDLean.Constructive.Cx.gam_gpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_gpt

/-- info: 'TDLean.Constructive.Cx.sx_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sx_diff

/-- info: 'TDLean.Constructive.Cx.gam_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_low

/-- info: 'TDLean.Constructive.Cx.gam_low_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_low_norm
