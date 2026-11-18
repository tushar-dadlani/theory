/-
  TDLean.Audit.ConstructiveWave936 -- axiom guards for: the digamma terms moved to the critical line (ps_int0, ps_ws); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiCrit

/-! ### W936

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ps_H_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_H_bd

/-- info: 'TDLean.Constructive.Cx.ps_H_bd0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_H_bd0

/-- info: 'TDLean.Constructive.Cx.ps_locE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_locE

/-- info: 'TDLean.Constructive.Cx.ps_abs0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_abs0

/-- info: 'TDLean.Constructive.Cx.ps_abs1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_abs1

/-- info: 'TDLean.Constructive.Cx.ps_absp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_absp

/-- info: 'TDLean.Constructive.Cx.psP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psP

/-- info: 'TDLean.Constructive.Cx.psK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psK

/-- info: 'TDLean.Constructive.Cx.psP_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psP_dec

/-- info: 'TDLean.Constructive.Cx.psP_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psP_loc

/-- info: 'TDLean.Constructive.Cx.PsFar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsFar

/-- info: 'TDLean.Constructive.Cx.ps_im01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_im01

/-- info: 'TDLean.Constructive.Cx.psK_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psK_pt

/-- info: 'TDLean.Constructive.Cx.psK_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psK_dec

/-- info: 'TDLean.Constructive.Cx.psK_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psK_loc

/-- info: 'TDLean.Constructive.Cx.ps_hy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_hy

/-- info: 'TDLean.Constructive.Cx.ps_hb1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_hb1

/-- info: 'TDLean.Constructive.Cx.ps_hb2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_hb2

/-- info: 'TDLean.Constructive.Cx.ps_vim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_vim

/-- info: 'TDLean.Constructive.Cx.ps_vre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_vre

/-- info: 'TDLean.Constructive.Cx.ps_qN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_qN

/-- info: 'TDLean.Constructive.Cx.ps_vside_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_vside_one

/-- info: 'TDLean.Constructive.Cx.ps_vside_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_vside_k

/-- info: 'TDLean.Constructive.Cx.ps_lim_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_lim_alg

/-- info: 'TDLean.Constructive.Cx.ps_shift_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_shift_one

/-- info: 'TDLean.Constructive.Cx.ps_shift_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_shift_k

/-- info: 'TDLean.Constructive.Cx.ps_tdneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_tdneg

/-- info: 'TDLean.Constructive.Cx.ps_cov' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_cov

/-- info: 'TDLean.Constructive.Cx.ps_cov_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_cov_loc

/-- info: 'TDLean.Constructive.Cx.ps_cov_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_cov_dec

/-- info: 'TDLean.Constructive.Cx.ps_int0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_int0

/-- info: 'TDLean.Constructive.Cx.psy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psy

/-- info: 'TDLean.Constructive.Cx.psy_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psy_far

/-- info: 'TDLean.Constructive.Cx.psy_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psy_abs

/-- info: 'TDLean.Constructive.Cx.ps_wz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_wz

/-- info: 'TDLean.Constructive.Cx.ps_z_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_z_far

/-- info: 'TDLean.Constructive.Cx.ps_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_inv

/-- info: 'TDLean.Constructive.Cx.ps_ws_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_ws_pt

/-- info: 'TDLean.Constructive.Cx.psK0_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psK0_loc

/-- info: 'TDLean.Constructive.Cx.psy_h01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psy_h01

/-- info: 'TDLean.Constructive.Cx.psK1_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psK1_loc

/-- info: 'TDLean.Constructive.Cx.psK1_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psK1_dec

/-- info: 'TDLean.Constructive.Cx.psK0_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psK0_dec

/-- info: 'TDLean.Constructive.Cx.ps_ws_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_ws_alg

/-- info: 'TDLean.Constructive.Cx.ps_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_ws
