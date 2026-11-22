/-
  TDLean.Audit.ConstructiveWave1270 -- axiom guards for: RH ⇔ subexponential growth of the Weil function; the lower bound q ≥ −q(0) under RH (rh_iff_window_subexp, rh_qshift_ge, rh_L2growth); Move 20

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinL2A

/-! ### W1270

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wl_exp_ge_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_exp_ge_one

/-- info: 'TDLean.Constructive.Cx.wl_half_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_half_eqv

/-- info: 'TDLean.Constructive.Cx.wl_exp_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_exp_eqv

/-- info: 'TDLean.Constructive.Cx.wl_le_abs_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_le_abs_exp

/-- info: 'TDLean.Constructive.Cx.QSubexp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QSubexp

/-- info: 'TDLean.Constructive.Cx.qsubexp_qgrowth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsubexp_qgrowth

/-- info: 'TDLean.Constructive.Cx.rh_qsubexp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_qsubexp

/-- info: 'TDLean.Constructive.Cx.qsubexp_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsubexp_rh

/-- info: 'TDLean.Constructive.Cx.rh_iff_window_subexp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_window_subexp

/-- info: 'TDLean.Constructive.Cx.rh_iff_window_subexp'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_window_subexp'

/-- info: 'TDLean.Constructive.Cx.qsP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsP

/-- info: 'TDLean.Constructive.Cx.wl_exp_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_exp_re_ge

/-- info: 'TDLean.Constructive.Cx.qsCos_line_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_line_ge

/-- info: 'TDLean.Constructive.Cx.qsP_re_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsP_re_alg

/-- info: 'TDLean.Constructive.Cx.qsP_linePos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsP_linePos

/-- info: 'TDLean.Constructive.Cx.qsP_lin_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsP_lin_re

/-- info: 'TDLean.Constructive.Cx.qsP_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsP_val

/-- info: 'TDLean.Constructive.Cx.rh_qshift_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_qshift_ge

/-- info: 'TDLean.Constructive.Cx.rh_qsq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_qsq_le

/-- info: 'TDLean.Constructive.Cx.q2W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2W

/-- info: 'TDLean.Constructive.Cx.q2W_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2W_loc

/-- info: 'TDLean.Constructive.Cx.q2WLoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2WLoc

/-- info: 'TDLean.Constructive.Cx.q2W_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2W_re

/-- info: 'TDLean.Constructive.Cx.L2Int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.L2Int

/-- info: 'TDLean.Constructive.Cx.L2Growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.L2Growth

/-- info: 'TDLean.Constructive.Cx.wl_absN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_absN

/-- info: 'TDLean.Constructive.Cx.wl_lin_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_lin_exp

/-- info: 'TDLean.Constructive.Cx.rh_L2growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_L2growth
