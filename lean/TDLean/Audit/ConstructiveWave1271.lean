/-
  TDLean.Audit.ConstructiveWave1271 -- axiom guards for: the Landau chain with a majorant in place of positivity (QsL, wlE_holo, wlx_taylor); Move 20

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinL2B

/-! ### W1271

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wlA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlA

/-- info: 'TDLean.Constructive.Cx.wl_q2W_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_q2W_bd

/-- info: 'TDLean.Constructive.Cx.wlA_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlA_loc

/-- info: 'TDLean.Constructive.Cx.q2W_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2W_eqv

/-- info: 'TDLean.Constructive.Cx.wlA_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlA_eqv

/-- info: 'TDLean.Constructive.Cx.wlA_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlA_re

/-- info: 'TDLean.Constructive.Cx.wl_A_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_A_nonneg

/-- info: 'TDLean.Constructive.Cx.wlA_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlA_re_nonneg

/-- info: 'TDLean.Constructive.Cx.QsL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QsL

/-- info: 'TDLean.Constructive.Cx.wl_F_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_F_abs

/-- info: 'TDLean.Constructive.Cx.wl_nF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_nF

/-- info: 'TDLean.Constructive.Cx.wle_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_norm

/-- info: 'TDLean.Constructive.Cx.wlePhi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlePhi

/-- info: 'TDLean.Constructive.Cx.wleL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wleL

/-- info: 'TDLean.Constructive.Cx.wle_phi_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_phi_re

/-- info: 'TDLean.Constructive.Cx.wle_phiL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_phiL

/-- info: 'TDLean.Constructive.Cx.wle_int_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_int_dom

/-- info: 'TDLean.Constructive.Cx.wle_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_dom

/-- info: 'TDLean.Constructive.Cx.wle_domF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_domF

/-- info: 'TDLean.Constructive.Cx.wle_domD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_domD

/-- info: 'TDLean.Constructive.Cx.wle_domR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_domR

/-- info: 'TDLean.Constructive.Cx.wleP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wleP

/-- info: 'TDLean.Constructive.Cx.wlePD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlePD

/-- info: 'TDLean.Constructive.Cx.wleLn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wleLn

/-- info: 'TDLean.Constructive.Cx.wleK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wleK

/-- info: 'TDLean.Constructive.Cx.wle_L0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_L0

/-- info: 'TDLean.Constructive.Cx.wle_Lle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_Lle

/-- info: 'TDLean.Constructive.Cx.wle_cn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_cn

/-- info: 'TDLean.Constructive.Cx.wle_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_bound

/-- info: 'TDLean.Constructive.Cx.wle_boundD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_boundD

/-- info: 'TDLean.Constructive.Cx.wle_remP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_remP

/-- info: 'TDLean.Constructive.Cx.wlE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlE

/-- info: 'TDLean.Constructive.Cx.wlED' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlED

/-- info: 'TDLean.Constructive.Cx.wlE_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlE_hasDeriv

/-- info: 'TDLean.Constructive.Cx.wlE_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlE_holo

/-- info: 'TDLean.Constructive.Cx.wlx_rem_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlx_rem_bd

/-- info: 'TDLean.Constructive.Cx.wlxComb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlxComb

/-- info: 'TDLean.Constructive.Cx.wlx_cb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlx_cb

/-- info: 'TDLean.Constructive.Cx.wlx_dlim_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlx_dlim_comb

/-- info: 'TDLean.Constructive.Cx.wlx_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlx_piece

/-- info: 'TDLean.Constructive.Cx.wlx_phi_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlx_phi_re

/-- info: 'TDLean.Constructive.Cx.wle_domA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_domA

/-- info: 'TDLean.Constructive.Cx.wle_boundA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wle_boundA

/-- info: 'TDLean.Constructive.Cx.wlx_phiB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlx_phiB

/-- info: 'TDLean.Constructive.Cx.wlx_taylor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wlx_taylor
