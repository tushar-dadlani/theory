/-
  TDLean.Audit.ConstructiveWave151 -- axiom guards for: Constructive ladder --
  exp of the integral of γ'/γ, without logarithms.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxExpLog

/-- info: 'TDLean.Constructive.Cx.uciC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uciC

/-- info: 'TDLean.Constructive.Cx.elin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elin_alg

/-- info: 'TDLean.Constructive.Cx.lin_hasDerivRM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_hasDerivRM

/-- info: 'TDLean.Constructive.Cx.csub_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.csub_alg2

/-- info: 'TDLean.Constructive.Cx.intI_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_const

/-- info: 'TDLean.Constructive.Cx.clamp_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clamp_abs_le

/-- info: 'TDLean.Constructive.Cx.uci_clamp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_clamp

/-- info: 'TDLean.Constructive.Cx.abs_ofQ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_ofQ_le

/-- info: 'TDLean.Constructive.Cx.clamp_dev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clamp_dev

/-- info: 'TDLean.Constructive.Cx.int_dev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_dev

/-- info: 'TDLean.Constructive.Cx.el_dec_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_dec_alg

/-- info: 'TDLean.Constructive.Cx.HasDerivI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivI

/-- info: 'TDLean.Constructive.Cx.lg_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_bd

/-- info: 'TDLean.Constructive.Cx.lstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lstep

/-- info: 'TDLean.Constructive.Cx.pΔ_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pΔ_nonneg

/-- info: 'TDLean.Constructive.Cx.pt_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_step

/-- info: 'TDLean.Constructive.Cx.pt_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_zero

/-- info: 'TDLean.Constructive.Cx.pt_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_last

/-- info: 'TDLean.Constructive.Cx.pt_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_ge

/-- info: 'TDLean.Constructive.Cx.pt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_le

/-- info: 'TDLean.Constructive.Cx.pt_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_abs

/-- info: 'TDLean.Constructive.Cx.pΔ_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pΔ_pos

/-- info: 'TDLean.Constructive.Cx.pt_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_succ

/-- info: 'TDLean.Constructive.Cx.pt_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pt_lt

/-- info: 'TDLean.Constructive.Cx.ptk_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ptk_mono

/-- info: 'TDLean.Constructive.Cx.el_step_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_step_alg

/-- info: 'TDLean.Constructive.Cx.el_neg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_neg_alg

/-- info: 'TDLean.Constructive.Cx.piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece

/-- info: 'TDLean.Constructive.Cx.piece_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.piece_sum

/-- info: 'TDLean.Constructive.Cx.pcB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcB

/-- info: 'TDLean.Constructive.Cx.pcS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcS

/-- info: 'TDLean.Constructive.Cx.width_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.width_le

/-- info: 'TDLean.Constructive.Cx.psum_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_mq

/-- info: 'TDLean.Constructive.Cx.Dk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Dk

/-- info: 'TDLean.Constructive.Cx.D_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_core

/-- info: 'TDLean.Constructive.Cx.D_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_step

/-- info: 'TDLean.Constructive.Cx.D_tele' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_tele

/-- info: 'TDLean.Constructive.Cx.pΔ_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pΔ_small

/-- info: 'TDLean.Constructive.Cx.exp_ld_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ld_approx

/-- info: 'TDLean.Constructive.Cx.D_last' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_last

/-- info: 'TDLean.Constructive.Cx.D_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D_first

/-- info: 'TDLean.Constructive.Cx.exp_logderiv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_logderiv
