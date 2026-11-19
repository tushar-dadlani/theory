/-
  TDLean.Audit.ConstructiveWave1051 -- axiom guards for: residues of every order on a rectangle, uniform in the order (ro_resid); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiRes

/-! ### W1051

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.roFB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roFB

/-- info: 'TDLean.Constructive.Cx.roK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roK

/-- info: 'TDLean.Constructive.Cx.roU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roU

/-- info: 'TDLean.Constructive.Cx.roFB_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roFB_respects

/-- info: 'TDLean.Constructive.Cx.pbox_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox_respects

/-- info: 'TDLean.Constructive.Cx.ro_c10' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_c10

/-- info: 'TDLean.Constructive.Cx.ro_negz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_negz

/-- info: 'TDLean.Constructive.Cx.ro_mul1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_mul1

/-- info: 'TDLean.Constructive.Cx.roK_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roK_mul

/-- info: 'TDLean.Constructive.Cx.roU_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roU_add

/-- info: 'TDLean.Constructive.Cx.roK_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roK_hasDeriv

/-- info: 'TDLean.Constructive.Cx.ro_ucs_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_ucs_const

/-- info: 'TDLean.Constructive.Cx.ro_pow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_pow_bd

/-- info: 'TDLean.Constructive.Cx.ro_pow_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_pow_ucs

/-- info: 'TDLean.Constructive.Cx.roU_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roU_ucs

/-- info: 'TDLean.Constructive.Cx.dball_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dball_respects

/-- info: 'TDLean.Constructive.Cx.ro_bd_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_bd_big

/-- info: 'TDLean.Constructive.Cx.roKp_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roKp_hasDeriv

/-- info: 'TDLean.Constructive.Cx.roU_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roU_hasDeriv

/-- info: 'TDLean.Constructive.Cx.roUp_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roUp_hasDeriv

/-- info: 'TDLean.Constructive.Cx.ro_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_one

/-- info: 'TDLean.Constructive.Cx.ro_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_cancel

/-- info: 'TDLean.Constructive.Cx.ro_cancel_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_cancel_neg

/-- info: 'TDLean.Constructive.Cx.roBB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roBB

/-- info: 'TDLean.Constructive.Cx.ro_abs_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_abs_sub

/-- info: 'TDLean.Constructive.Cx.ro_abs_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_abs_in

/-- info: 'TDLean.Constructive.Cx.ro_in_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_in_box

/-- info: 'TDLean.Constructive.Cx.ro_absq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_absq

/-- info: 'TDLean.Constructive.Cx.ro_lines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_lines

/-- info: 'TDLean.Constructive.Cx.ro_bdry_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_bdry_h

/-- info: 'TDLean.Constructive.Cx.ro_bdry_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_bdry_v

/-- info: 'TDLean.Constructive.Cx.roK_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roK_ucs

/-- info: 'TDLean.Constructive.Cx.roK_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roK_bd

/-- info: 'TDLean.Constructive.Cx.roU_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roU_bd

/-- info: 'TDLean.Constructive.Cx.roKK_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roKK_alg

/-- info: 'TDLean.Constructive.Cx.ro_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_pow2

/-- info: 'TDLean.Constructive.Cx.roKK_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roKK_pow

/-- info: 'TDLean.Constructive.Cx.ro_int_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_int_K

/-- info: 'TDLean.Constructive.Cx.roU1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roU1_alg

/-- info: 'TDLean.Constructive.Cx.ro_int_U' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_int_U

/-- info: 'TDLean.Constructive.Cx.ro_int_K1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_int_K1

/-- info: 'TDLean.Constructive.Cx.ro_pk1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_pk1

/-- info: 'TDLean.Constructive.Cx.ro_pk2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_pk2

/-- info: 'TDLean.Constructive.Cx.roMono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roMono

/-- info: 'TDLean.Constructive.Cx.ro_U_ucs_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_U_ucs_r

/-- info: 'TDLean.Constructive.Cx.ro_mono_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_mono_ucs

/-- info: 'TDLean.Constructive.Cx.ro_mono_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_mono_lo

/-- info: 'TDLean.Constructive.Cx.ro_mono_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_mono_eq

/-- info: 'TDLean.Constructive.Cx.ro_mono_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_mono_hi

/-- info: 'TDLean.Constructive.Cx.roQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roQ

/-- info: 'TDLean.Constructive.Cx.roQ_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roQ_ucs

/-- info: 'TDLean.Constructive.Cx.roV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roV

/-- info: 'TDLean.Constructive.Cx.roV_succ_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roV_succ_lt

/-- info: 'TDLean.Constructive.Cx.roV_succ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roV_succ_eq

/-- info: 'TDLean.Constructive.Cx.roV_zero_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roV_zero_eq

/-- info: 'TDLean.Constructive.Cx.roV_succ_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roV_succ_gt

/-- info: 'TDLean.Constructive.Cx.ro_step_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_step_alg

/-- info: 'TDLean.Constructive.Cx.roQ_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.roQ_int

/-- info: 'TDLean.Constructive.Cx.ro_esum_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_esum_assoc

/-- info: 'TDLean.Constructive.Cx.ro_perim' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_perim

/-- info: 'TDLean.Constructive.Cx.ro_err_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_err_q

/-- info: 'TDLean.Constructive.Cx.ro_resid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ro_resid
