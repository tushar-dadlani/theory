/-
  TDLean.Audit.ConstructiveWave785 -- axiom guards for: all 21 zeros of ξ′ up to height 51.5 are on the critical line and simple (W785): tools for adding
  certified points to a sign sample of `Ξ′` (`Cx.RXd_odd`, `Cx.RXd_le_of_quot`, `Cx.lv_neg_near`, `Cx.dwf_ext`,
  `Cx.mok_ext`, `Cx.altS`, `Cx.tIn`); `Ξ(51.5) ≥ 1/(10²¹+1)` (`Cx.xi515_ge`), `Ξ′(51.5) < 0` (`Cx.xid515_neg`, from
  the top-side condition `Cx.tq515` of W780 on the line), the sign one modulus step below (`Cx.xid_t1_neg`), the
  Rolle sample with the mirror pair added (`Cx.dsample515x`: 22 points, 21 sign changes); deficit `0`
  (`Cx.xid_full_515`); `Cx.xid_zeros21` (21 exact zeros of `ξ′` on the line, pairwise apart), `Cx.xid_zeros_515`,
  `Cx.xid_online_515` (every zero of `ξ′` in the rectangle is on the line), `Cx.xid_simple_515` (all simple).
  One rectangle of bounded height; nothing above `51.5`; the Riemann hypothesis is open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSampleExt
import TDLean.Constructive.CxXidFull515

/-! ### W785

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.RXd_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_odd

/-- info: 'TDLean.Constructive.Cx.dg_mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dg_mirror

/-- info: 'TDLean.Constructive.Cx.im_mul_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_mul_ofR

/-- info: 'TDLean.Constructive.Cx.RXd_quot_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_quot_core

/-- info: 'TDLean.Constructive.Cx.RXd_le_of_quot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_le_of_quot

/-- info: 'TDLean.Constructive.Cx.neg_inv_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_inv_half

/-- info: 'TDLean.Constructive.Cx.lv_neg_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lv_neg_near

/-- info: 'TDLean.Constructive.Cx.DgAt.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DgAt.mono

/-- info: 'TDLean.Constructive.Cx.se_mq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.se_mq_le

/-- info: 'TDLean.Constructive.Cx.DOk.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DOk.mono

/-- info: 'TDLean.Constructive.Cx.DWf.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DWf.mono

/-- info: 'TDLean.Constructive.Cx.MOk.mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MOk.mono

/-- info: 'TDLean.Constructive.Cx.MOk.all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MOk.all

/-- info: 'TDLean.Constructive.Cx.MOk.snoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MOk.snoc

/-- info: 'TDLean.Constructive.Cx.DOk.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DOk.snoc

/-- info: 'TDLean.Constructive.Cx.DWf.ok_of_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DWf.ok_of_lb

/-- info: 'TDLean.Constructive.Cx.dwf_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dwf_ext

/-- info: 'TDLean.Constructive.Cx.mok_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mok_ext

/-- info: 'TDLean.Constructive.Cx.altS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.altS

/-- info: 'TDLean.Constructive.Cx.alt_of_altS' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alt_of_altS

/-- info: 'TDLean.Constructive.Cx.ext_signs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ext_signs

/-- info: 'TDLean.Constructive.Cx.tIn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tIn

/-- info: 'TDLean.Constructive.Cx.tIn_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tIn_le

/-- info: 'TDLean.Constructive.Cx.tIn_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tIn_ge

/-- info: 'TDLean.Constructive.Cx.tIn_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tIn_sub

/-- info: 'TDLean.Constructive.Cx.tIn_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tIn_top

/-- info: 'TDLean.Constructive.Cx.tIn_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tIn_bot

/-- info: 'TDLean.Constructive.Cx.tIn_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tIn_abs

/-- info: 'TDLean.Constructive.Cx.tIn_mok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tIn_mok

/-- info: 'TDLean.Constructive.Cx.lv_neg_tIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lv_neg_tIn

/-- info: 'TDLean.Constructive.Cx.zb515' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zb515

/-- info: 'TDLean.Constructive.Cx.zline515_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zline515_box

/-- info: 'TDLean.Constructive.Cx.ph515_phok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ph515_phok

/-- info: 'TDLean.Constructive.Cx.c43' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c43

/-- info: 'TDLean.Constructive.Cx.exp43_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp43_le

/-- info: 'TDLean.Constructive.Cx.mXi_ok43' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mXi_ok43

/-- info: 'TDLean.Constructive.Cx.xi515_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi515_ge

/-- info: 'TDLean.Constructive.Cx.kd515' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kd515

/-- info: 'TDLean.Constructive.Cx.z515_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z515_line

/-- info: 'TDLean.Constructive.Cx.xid515_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid515_neg

/-- info: 'TDLean.Constructive.Cx.n515_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.n515_pos

/-- info: 'TDLean.Constructive.Cx.t1x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.t1x

/-- info: 'TDLean.Constructive.Cx.t1x_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.t1x_abs

/-- info: 'TDLean.Constructive.Cx.t1x_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.t1x_ge

/-- info: 'TDLean.Constructive.Cx.xid_t1_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_t1_neg

/-- info: 'TDLean.Constructive.Cx.kd515_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kd515_le

/-- info: 'TDLean.Constructive.Cx.dg_t1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dg_t1

/-- info: 'TDLean.Constructive.Cx.hi515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hi515

/-- info: 'TDLean.Constructive.Cx.lo515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lo515

/-- info: 'TDLean.Constructive.Cx.dpts_m515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dpts_m515

/-- info: 'TDLean.Constructive.Cx.pts515x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pts515x

/-- info: 'TDLean.Constructive.Cx.dwf515x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dwf515x

/-- info: 'TDLean.Constructive.Cx.mok515x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mok515x

/-- info: 'TDLean.Constructive.Cx.signs515x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.signs515x

/-- info: 'TDLean.Constructive.Cx.alt515x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alt515x

/-- info: 'TDLean.Constructive.Cx.dsample515x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsample515x

/-- info: 'TDLean.Constructive.Cx.dsample515x_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsample515x_V

/-- info: 'TDLean.Constructive.Cx.xid_full_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_full_515

/-- info: 'TDLean.Constructive.Cx.st515x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.st515x

/-- info: 'TDLean.Constructive.Cx.xid_zeros21' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_zeros21

/-- info: 'TDLean.Constructive.Cx.xid_zeros_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_zeros_515

/-- info: 'TDLean.Constructive.Cx.xid_online_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_online_515

/-- info: 'TDLean.Constructive.Cx.xid_simple_515' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_simple_515
