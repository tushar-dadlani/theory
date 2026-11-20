/-
  TDLean.Audit.ConstructiveWave1112 -- axiom guards for: the Laplace transform of C − q is holomorphic on Re s > 0 (QsH, qE, qE_holo); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftE

/-! ### W1112

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.QsH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QsH

/-- info: 'TDLean.Constructive.Cx.qeFk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeFk

/-- info: 'TDLean.Constructive.Cx.qe_mF_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_mF_bd

/-- info: 'TDLean.Constructive.Cx.qe_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_loc

/-- info: 'TDLean.Constructive.Cx.qeD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeD

/-- info: 'TDLean.Constructive.Cx.qeD_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeD_loc

/-- info: 'TDLean.Constructive.Cx.qe_ofR_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_ofR_sub

/-- info: 'TDLean.Constructive.Cx.qe_mF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_mF

/-- info: 'TDLean.Constructive.Cx.qe_fac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_fac

/-- info: 'TDLean.Constructive.Cx.qe_re_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_re_lin

/-- info: 'TDLean.Constructive.Cx.qe_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_norm

/-- info: 'TDLean.Constructive.Cx.qe_exp_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_exp_core

/-- info: 'TDLean.Constructive.Cx.qe_poly_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_poly_exp

/-- info: 'TDLean.Constructive.Cx.qePhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qePhi

/-- info: 'TDLean.Constructive.Cx.qeL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeL

/-- info: 'TDLean.Constructive.Cx.qe_phi_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_phi_re

/-- info: 'TDLean.Constructive.Cx.qe_dsum_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_dsum_nonneg

/-- info: 'TDLean.Constructive.Cx.qe_le_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_le_dsum

/-- info: 'TDLean.Constructive.Cx.qe_phiL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_phiL

/-- info: 'TDLean.Constructive.Cx.qe_re_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_re_cmul

/-- info: 'TDLean.Constructive.Cx.qe_int_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_int_dom

/-- info: 'TDLean.Constructive.Cx.qe4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe4

/-- info: 'TDLean.Constructive.Cx.qe_q_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_q_le

/-- info: 'TDLean.Constructive.Cx.qe_pwn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_pwn

/-- info: 'TDLean.Constructive.Cx.qe_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_dom

/-- info: 'TDLean.Constructive.Cx.qe_exp0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_exp0

/-- info: 'TDLean.Constructive.Cx.qe_domF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_domF

/-- info: 'TDLean.Constructive.Cx.qe_negm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_negm

/-- info: 'TDLean.Constructive.Cx.qe_domD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_domD

/-- info: 'TDLean.Constructive.Cx.qe_rem_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_rem_alg

/-- info: 'TDLean.Constructive.Cx.qe_pw1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_pw1

/-- info: 'TDLean.Constructive.Cx.qe_shift_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_shift_exp

/-- info: 'TDLean.Constructive.Cx.qe_domR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_domR

/-- info: 'TDLean.Constructive.Cx.qeP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeP

/-- info: 'TDLean.Constructive.Cx.qePD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qePD

/-- info: 'TDLean.Constructive.Cx.qeLn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeLn

/-- info: 'TDLean.Constructive.Cx.qeK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeK

/-- info: 'TDLean.Constructive.Cx.qe_L0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_L0

/-- info: 'TDLean.Constructive.Cx.qe_Lle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_Lle

/-- info: 'TDLean.Constructive.Cx.qe_cn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_cn

/-- info: 'TDLean.Constructive.Cx.qe_argn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_argn

/-- info: 'TDLean.Constructive.Cx.qe_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_bound

/-- info: 'TDLean.Constructive.Cx.qe_boundD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_boundD

/-- info: 'TDLean.Constructive.Cx.qe_remP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qe_remP

/-- info: 'TDLean.Constructive.Cx.qeDom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qeDom

/-- info: 'TDLean.Constructive.Cx.qE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qE

/-- info: 'TDLean.Constructive.Cx.qED' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qED

/-- info: 'TDLean.Constructive.Cx.qE_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qE_hasDeriv

/-- info: 'TDLean.Constructive.Cx.qE_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qE_holo
