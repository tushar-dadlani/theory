/-
  TDLean.Audit.EllApartGuards -- axiom guards for C3-7 (apartness): the lower bound `‖θ₁(x)‖ ≥ ‖D(x)‖/12` and
  the explicit apartness of `θ₁(π(A + Bi)/(N+1))` (`CxEllApart`), inverses of `θ₁`/`XD` off the lattice
  (`CxEllApart2`), of `XN`, `XN ∓ XD` and the values `x`, `1/x`, `1/(x² − 1)` at odd `p`-torsion points
  (`CxEllApart3`), and the Cx-level `InvOrbit` (`CxEllOrbit`).
-/
import TDLean.Constructive.CxEllOrbit

open TDLean.Constructive

/-- info: 'TDLean.Constructive.Cx.ap_fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_fact

/-- info: 'TDLean.Constructive.Cx.ap_bzt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_bzt

/-- info: 'TDLean.Constructive.Cx.ap_bzt_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_bzt_D

/-- info: 'TDLean.Constructive.Cx.ap_expo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_expo

/-- info: 'TDLean.Constructive.Cx.ap_ph_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_ph_bd

/-- info: 'TDLean.Constructive.Cx.ap_term_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_term_bd

/-- info: 'TDLean.Constructive.Cx.ap_E3_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_E3_le

/-- info: 'TDLean.Constructive.Cx.ap_b_ratio' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_b_ratio

/-- info: 'TDLean.Constructive.Cx.ap_b1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_b1

/-- info: 'TDLean.Constructive.Cx.ap_tail_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_tail_bd

/-- info: 'TDLean.Constructive.Cx.ap_dLim_g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_dLim_g0

/-- info: 'TDLean.Constructive.Cx.ap_th1_g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_th1_g0

/-- info: 'TDLean.Constructive.Cx.ap_g0_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_g0_ge

/-- info: 'TDLean.Constructive.Cx.ap_th1_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_th1_D

/-- info: 'TDLean.Constructive.Cx.ap_D_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_D_re

/-- info: 'TDLean.Constructive.Cx.ap_D_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_D_im

/-- info: 'TDLean.Constructive.Cx.ap_D_F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_D_F

/-- info: 'TDLean.Constructive.Cx.apF_pm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apF_pm

/-- info: 'TDLean.Constructive.Cx.ap_exp_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_exp_facts

/-- info: 'TDLean.Constructive.Cx.ap_F_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_F_box

/-- info: 'TDLean.Constructive.Cx.ap_th1_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_th1_box

/-- info: 'TDLean.Constructive.Cx.ap_th1_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_th1_apart

/-- info: 'TDLean.Constructive.Cx.th1_shZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.th1_shZ

/-- info: 'TDLean.Constructive.Cx.apRed_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apRed_bd

/-- info: 'TDLean.Constructive.Cx.ap_red_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_red_pos

/-- info: 'TDLean.Constructive.Cx.ap_th1_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_th1_inv

/-- info: 'TDLean.Constructive.Cx.ap_XD_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_XD_inv

/-- info: 'TDLean.Constructive.Cx.ap_pt_v0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_pt_v0

/-- info: 'TDLean.Constructive.Cx.ap_th3_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_th3_inv

/-- info: 'TDLean.Constructive.Cx.ap_XN_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_XN_inv

/-- info: 'TDLean.Constructive.Cx.ap_ihalf_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_ihalf_val

/-- info: 'TDLean.Constructive.Cx.ap_XNmD_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_XNmD_inv

/-- info: 'TDLean.Constructive.Cx.ap_XNpD_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_XNpD_inv

/-- info: 'TDLean.Constructive.Cx.apXv_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apXv_spec

/-- info: 'TDLean.Constructive.Cx.apXv_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apXv_inv

/-- info: 'TDLean.Constructive.Cx.apXm_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apXm_inv

/-- info: 'TDLean.Constructive.Cx.ap_val_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_val_eq

/-- info: 'TDLean.Constructive.Cx.apXv_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apXv_lat

/-- info: 'TDLean.Constructive.Cx.apXv_mulI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apXv_mulI

/-- info: 'TDLean.Constructive.Cx.ap_dvd_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_dvd_pow

/-- info: 'TDLean.Constructive.Cx.ap_orb_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_orb_pos

/-- info: 'TDLean.Constructive.Cx.ap_orb_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.ap_orb_close

/-- info: 'TDLean.Constructive.Cx.apOx_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apOx_step

/-- info: 'TDLean.Constructive.Cx.apOrbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apOrbit

/-- info: 'TDLean.Constructive.Cx.apOrbit_xs0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apOrbit_xs0

/-- info: 'TDLean.Constructive.Cx.apOrbit_mulI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cx.apOrbit_mulI
