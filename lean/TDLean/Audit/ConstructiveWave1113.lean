/-
  TDLean.Audit.ConstructiveWave1113 -- axiom guards for: a sharp exponential Taylor tail and the Taylor expansion of the Laplace transform at s = 3 (qx_exp_tail, qx_taylor); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftX

/-! ### W1113

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qx_pw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_pw_le

/-- info: 'TDLean.Constructive.Cx.qx_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_term

/-- info: 'TDLean.Constructive.Cx.qx_esum_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_esum_nonneg

/-- info: 'TDLean.Constructive.Cx.qx_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_part

/-- info: 'TDLean.Constructive.Cx.qx_exp_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_exp_tail

/-- info: 'TDLean.Constructive.Cx.qxr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qxr

/-- info: 'TDLean.Constructive.Cx.qxc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qxc

/-- info: 'TDLean.Constructive.Cx.qx_powR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_powR

/-- info: 'TDLean.Constructive.Cx.qx_pow_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_pow_mul

/-- info: 'TDLean.Constructive.Cx.qx_term_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_term_pt

/-- info: 'TDLean.Constructive.Cx.qx_sum_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_sum_pt

/-- info: 'TDLean.Constructive.Cx.qxRem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qxRem

/-- info: 'TDLean.Constructive.Cx.qx_rem_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_rem_pt

/-- info: 'TDLean.Constructive.Cx.qxb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qxb

/-- info: 'TDLean.Constructive.Cx.qx_ee' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_ee

/-- info: 'TDLean.Constructive.Cx.qx_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_alg

/-- info: 'TDLean.Constructive.Cx.qx_rem_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_rem_bd

/-- info: 'TDLean.Constructive.Cx.qxComb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qxComb

/-- info: 'TDLean.Constructive.Cx.qx_cb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_cb

/-- info: 'TDLean.Constructive.Cx.qx_dlim_comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_dlim_comb

/-- info: 'TDLean.Constructive.Cx.qx_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_piece

/-- info: 'TDLean.Constructive.Cx.qx_dlim_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_dlim_le

/-- info: 'TDLean.Constructive.Cx.qx_phiB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_phiB

/-- info: 'TDLean.Constructive.Cx.qx_taylor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qx_taylor
