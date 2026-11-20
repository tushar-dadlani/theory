/-
  TDLean.Audit.ConstructiveWave1100 -- axiom guards for: the one-parameter Weil function q(u) and RH ⇒ q(u) ≤ q(0) for every real u (qSh, rh_qshift_le); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShift

/-! ### W1100

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qsCos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos

/-- info: 'TDLean.Constructive.Cx.qsCosE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCosE

/-- info: 'TDLean.Constructive.Cx.qs_paE_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_paE_neg

/-- info: 'TDLean.Constructive.Cx.qs_paE_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_paE_nn

/-- info: 'TDLean.Constructive.Cx.qsCos_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_even

/-- info: 'TDLean.Constructive.Cx.qs_re_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_re_pos

/-- info: 'TDLean.Constructive.Cx.qs_re_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_re_neg

/-- info: 'TDLean.Constructive.Cx.qs_uy_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_uy_le

/-- info: 'TDLean.Constructive.Cx.qs_exp_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_exp_bd

/-- info: 'TDLean.Constructive.Cx.qsCB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCB

/-- info: 'TDLean.Constructive.Cx.qsCos_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_bd

/-- info: 'TDLean.Constructive.Cx.cm_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cm_bd

/-- info: 'TDLean.Constructive.Cx.AdmW.cosMul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.AdmW.cosMul

/-- info: 'TDLean.Constructive.Cx.qAdm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qAdm

/-- info: 'TDLean.Constructive.Cx.qSh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSh

/-- info: 'TDLean.Constructive.Cx.qs_line_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_line_re

/-- info: 'TDLean.Constructive.Cx.qs_line_re'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_line_re'

/-- info: 'TDLean.Constructive.Cx.qs_exp_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_exp_re_le

/-- info: 'TDLean.Constructive.Cx.qs_exp_re_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_exp_re_one

/-- info: 'TDLean.Constructive.Cx.qs_half_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_half_re

/-- info: 'TDLean.Constructive.Cx.qsCos_line_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_line_le

/-- info: 'TDLean.Constructive.Cx.qs_line_im0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_line_im0

/-- info: 'TDLean.Constructive.Cx.qs_line_im0'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_line_im0'

/-- info: 'TDLean.Constructive.Cx.qsCos_line_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_line_zero

/-- info: 'TDLean.Constructive.Cx.qsD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsD

/-- info: 'TDLean.Constructive.Cx.qsD_re_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsD_re_alg

/-- info: 'TDLean.Constructive.Cx.qsD_linePos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsD_linePos

/-- info: 'TDLean.Constructive.Cx.qs_lin_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qs_lin_re

/-- info: 'TDLean.Constructive.Cx.qsD_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsD_val

/-- info: 'TDLean.Constructive.Cx.rh_qshift_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_qshift_le
