/-
  TDLean.Audit.ConstructiveWave158 -- axiom guards for: Constructive ladder --
  log(1+u) = u - u^2/2 + O(u^3), log of a shift and of a real scaling

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLog1p

/-- info: 'TDLean.Constructive.Cx.psumN_rem3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumN_rem3

/-- info: 'TDLean.Constructive.Cx.er3_lim_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.er3_lim_alg

/-- info: 'TDLean.Constructive.Cx.exp_rem3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_rem3

/-- info: 'TDLean.Constructive.Cx.l1p_hu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.l1p_hu

/-- info: 'TDLean.Constructive.Cx.l1p_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.l1p_main

/-- info: 'TDLean.Constructive.Cx.l1p_pr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.l1p_pr

/-- info: 'TDLean.Constructive.Cx.norm_ecoef2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ecoef2

/-- info: 'TDLean.Constructive.Cx.cubic_combine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cubic_combine

/-- info: 'TDLean.Constructive.Cx.log_cubic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_cubic

/-- info: 'TDLean.Constructive.Cx.log_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_one

/-- info: 'TDLean.Constructive.Cx.ld1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld1

/-- info: 'TDLean.Constructive.Cx.ld1p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld1p

/-- info: 'TDLean.Constructive.Cx.log1p_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log1p_lip

/-- info: 'TDLean.Constructive.Cx.exp_inj_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_inj_small

/-- info: 'TDLean.Constructive.Cx.dm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dm_alg

/-- info: 'TDLean.Constructive.Cx.exp_neg_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_log

/-- info: 'TDLean.Constructive.Cx.abs_im_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_im_log

/-- info: 'TDLean.Constructive.Cx.log_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_shift

/-- info: 'TDLean.Constructive.Cx.log_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_scale
