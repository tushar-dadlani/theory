/-
  TDLean.Audit.ConstructiveWave1122 -- axiom guards for: no zeros of ξ off the line under q bounded above, by Grönwall (qgr_nozero, qgr_rh); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftV

/-! ### W1122

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qgrC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrC

/-- info: 'TDLean.Constructive.Cx.qgr_xi_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_xi_low

/-- info: 'TDLean.Constructive.Cx.qgr_pos_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_pos_false

/-- info: 'TDLean.Constructive.Cx.qgr_zero_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_zero_norm

/-- info: 'TDLean.Constructive.Cx.qgr_sbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_sbd

/-- info: 'TDLean.Constructive.Cx.qgrSz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrSz

/-- info: 'TDLean.Constructive.Cx.qgrB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrB

/-- info: 'TDLean.Constructive.Cx.qgr_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_alg

/-- info: 'TDLean.Constructive.Cx.qgr_solve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_solve

/-- info: 'TDLean.Constructive.Cx.qgr_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_c

/-- info: 'TDLean.Constructive.Cx.qgr_dbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_dbd

/-- info: 'TDLean.Constructive.Cx.qgrα' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrα

/-- info: 'TDLean.Constructive.Cx.qgrD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrD

/-- info: 'TDLean.Constructive.Cx.qgrD_nD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgrD_nD

/-- info: 'TDLean.Constructive.Cx.qgr_exp_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_exp_low

/-- info: 'TDLean.Constructive.Cx.qgr_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_main

/-- info: 'TDLean.Constructive.Cx.qgm_qC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_qC

/-- info: 'TDLean.Constructive.Cx.qgm_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_inv

/-- info: 'TDLean.Constructive.Cx.qgm_one_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_one_alg

/-- info: 'TDLean.Constructive.Cx.qgm_z1_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_z1_apart

/-- info: 'TDLean.Constructive.Cx.qgm_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_re

/-- info: 'TDLean.Constructive.Cx.qgm_dbl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_dbl

/-- info: 'TDLean.Constructive.Cx.qgm_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_sub

/-- info: 'TDLean.Constructive.Cx.qgm_re_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_re_low

/-- info: 'TDLean.Constructive.Cx.qgm_half_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_half_apart

/-- info: 'TDLean.Constructive.Cx.qgm_xi_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgm_xi_zero

/-- info: 'TDLean.Constructive.Cx.qgr_alpha_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_alpha_le

/-- info: 'TDLean.Constructive.Cx.qgr_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_nozero

/-- info: 'TDLean.Constructive.Cx.qgr_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qgr_rh
