/-
  TDLean.Audit.ConstructiveWave157 -- axiom guards for: Constructive ladder --
  Gauss's formula with a rate

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGauss

/-- info: 'TDLean.Constructive.mq_succ_eqv'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.mq_succ_eqv'

/-- info: 'TDLean.Constructive.R.pw_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pw_mono

/-- info: 'TDLean.Constructive.R.pw_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pw_gap

/-- info: 'TDLean.Constructive.R.exp_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_gap

/-- info: 'TDLean.Constructive.R.exp_neg_mq_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_neg_mq_mul

/-- info: 'TDLean.Constructive.R.gauss_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.gauss_pt

/-- info: 'TDLean.Constructive.Cx.ga_rx_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_rx_alg

/-- info: 'TDLean.Constructive.Cx.gaG_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaG_real

/-- info: 'TDLean.Constructive.Cx.gaD_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaD_re

/-- info: 'TDLean.Constructive.Cx.gaG_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaG_norm

/-- info: 'TDLean.Constructive.Cx.gauss_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_right

/-- info: 'TDLean.Constructive.Cx.ga_exl_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_exl_alg

/-- info: 'TDLean.Constructive.Cx.ga_dif_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_dif_alg

/-- info: 'TDLean.Constructive.Cx.gauss_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_left

/-- info: 'TDLean.Constructive.Cx.n_lt_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.n_lt_two_pow

/-- info: 'TDLean.Constructive.Cx.n_le_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.n_le_two_pow

/-- info: 'TDLean.Constructive.Cx.lnat_le_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_le_pow

/-- info: 'TDLean.Constructive.Cx.lnat_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_abs

/-- info: 'TDLean.Constructive.Cx.ga_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_shift

/-- info: 'TDLean.Constructive.Cx.gaU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaU

/-- info: 'TDLean.Constructive.Cx.gaT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gaT

/-- info: 'TDLean.Constructive.Cx.zs2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zs2

/-- info: 'TDLean.Constructive.Cx.ns2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns2

/-- info: 'TDLean.Constructive.Cx.ga_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_bound

/-- info: 'TDLean.Constructive.Cx.ga_negr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_negr

/-- info: 'TDLean.Constructive.Cx.ga_solve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_solve

/-- info: 'TDLean.Constructive.Cx.re_ofR_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_ofR_mul_le

/-- info: 'TDLean.Constructive.Cx.ga_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_dom

/-- info: 'TDLean.Constructive.Cx.ga_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ga_real

/-- info: 'TDLean.Constructive.Cx.gauss_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_rate
