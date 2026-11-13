/-
  TDLean.Audit.ConstructiveWave767 -- axiom guards for: Rolle's theorem for sign samples of Ξ; the derivative
  Ξ′ on the line with an explicit modulus (`Cx.RXi_deriv`); a grid mean value theorem with the witness as data
  (`Cx.RolleQ.mvt`, `Cx.RolleQ.rolle`); the derivative sample of a sign sample (`Cx.SSample.rolle`, V points of
  alternating strict sign, `Cx.SSample.rolle_V : V′ = V − 1`); V − 1 approximate critical points
  (`Cx.SSample.rolle_zeros`); the instance below height 51.5 (20 points, 19 sign changes). Lower bounds for
  sign changes of Ξ′ from a given sample of Ξ only; no zero count for ξ′, Speiser's equivalence not established

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiRolle
import TDLean.Constructive.CxRolle51

/-! ### W767

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.RXd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd

/-- info: 'TDLean.Constructive.Cx.RXd_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_respects

/-- info: 'TDLean.Constructive.Cx.wLine_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_add

/-- info: 'TDLean.Constructive.Cx.re_mul_dir' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_mul_dir

/-- info: 'TDLean.Constructive.Cx.half_mul_abs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_mul_abs_le

/-- info: 'TDLean.Constructive.Cx.re_lin_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_lin_le

/-- info: 'TDLean.Constructive.Cx.xdω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xdω

/-- info: 'TDLean.Constructive.Cx.RXi_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_deriv

/-- info: 'TDLean.Constructive.Cx.RolleQ.Der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.Der

/-- info: 'TDLean.Constructive.Cx.RolleQ.Der.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.Der.neg

/-- info: 'TDLean.Constructive.Cx.RolleQ.Der.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.Der.step

/-- info: 'TDLean.Constructive.Cx.RolleQ.grid_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.grid_succ

/-- info: 'TDLean.Constructive.Cx.RolleQ.tele_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.tele_zero

/-- info: 'TDLean.Constructive.Cx.RolleQ.tele_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.tele_succ

/-- info: 'TDLean.Constructive.Cx.RolleQ.Der.tele' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.Der.tele

/-- info: 'TDLean.Constructive.Cx.RolleQ.geT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.geT

/-- info: 'TDLean.Constructive.Cx.RolleQ.geT_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.geT_true

/-- info: 'TDLean.Constructive.Cx.RolleQ.geT_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.geT_false

/-- info: 'TDLean.Constructive.Cx.RolleQ.fstT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.fstT

/-- info: 'TDLean.Constructive.Cx.RolleQ.fstT_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.fstT_spec

/-- info: 'TDLean.Constructive.Cx.RolleQ.idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.idx

/-- info: 'TDLean.Constructive.Cx.RolleQ.add_cancel_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.add_cancel_le

/-- info: 'TDLean.Constructive.Cx.RolleQ.mvt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.mvt

/-- info: 'TDLean.Constructive.Cx.RolleQ.K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.K

/-- info: 'TDLean.Constructive.Cx.RolleQ.M' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.M

/-- info: 'TDLean.Constructive.Cx.RolleQ.step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.step

/-- info: 'TDLean.Constructive.Cx.RolleQ.pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.pt

/-- info: 'TDLean.Constructive.Cx.RolleQ.mq_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.mq_two

/-- info: 'TDLean.Constructive.Cx.RolleQ.sum_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.sum_eqv

/-- info: 'TDLean.Constructive.Cx.RolleQ.eight_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.eight_eqv

/-- info: 'TDLean.Constructive.Cx.RolleQ.rolle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RolleQ.rolle

/-- info: 'TDLean.Constructive.Cx.RXi_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXi_der

/-- info: 'TDLean.Constructive.Cx.neg_flip1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_flip1

/-- info: 'TDLean.Constructive.Cx.neg_flip2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_flip2

/-- info: 'TDLean.Constructive.Cx.neg_flip3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_flip3

/-- info: 'TDLean.Constructive.Cx.rollePt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rollePt

/-- info: 'TDLean.Constructive.Cx.rolle_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle_up

/-- info: 'TDLean.Constructive.Cx.rolle_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle_dn

/-- info: 'TDLean.Constructive.Cx.xdW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xdW

/-- info: 'TDLean.Constructive.Cx.RXd_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RXd_uc

/-- info: 'TDLean.Constructive.Cx.xdPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xdPt

/-- info: 'TDLean.Constructive.Cx.xdPt'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xdPt'

/-- info: 'TDLean.Constructive.Cx.xid_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_small

/-- info: 'TDLean.Constructive.Cx.xid_small'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_small'

/-- info: 'TDLean.Constructive.Cx.DgAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DgAt

/-- info: 'TDLean.Constructive.Cx.DOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DOk

/-- info: 'TDLean.Constructive.Cx.DWf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DWf

/-- info: 'TDLean.Constructive.Cx.DOk.wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DOk.wf

/-- info: 'TDLean.Constructive.Cx.bsg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bsg

/-- info: 'TDLean.Constructive.Cx.dBuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dBuild

/-- info: 'TDLean.Constructive.Cx.dTop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dTop

/-- info: 'TDLean.Constructive.Cx.dBuild_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dBuild_ok

/-- info: 'TDLean.Constructive.Cx.dTop_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dTop_ok

/-- info: 'TDLean.Constructive.Cx.DOk.all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DOk.all

/-- info: 'TDLean.Constructive.Cx.DWf.all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DWf.all

/-- info: 'TDLean.Constructive.Cx.neg_invSucc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_invSucc_le

/-- info: 'TDLean.Constructive.Cx.zBuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zBuild

/-- info: 'TDLean.Constructive.Cx.zTop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zTop

/-- info: 'TDLean.Constructive.Cx.ZOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZOk

/-- info: 'TDLean.Constructive.Cx.ZWf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZWf

/-- info: 'TDLean.Constructive.Cx.ZOk.wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZOk.wf

/-- info: 'TDLean.Constructive.Cx.ZOk.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZOk.mono

/-- info: 'TDLean.Constructive.Cx.zspan' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zspan

/-- info: 'TDLean.Constructive.Cx.zBuild_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zBuild_ok

/-- info: 'TDLean.Constructive.Cx.zTop_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zTop_ok

/-- info: 'TDLean.Constructive.Cx.zBuild_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zBuild_len

/-- info: 'TDLean.Constructive.Cx.zTop_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zTop_len

/-- info: 'TDLean.Constructive.Cx.ZOk.all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZOk.all

/-- info: 'TDLean.Constructive.Cx.ZWf.all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZWf.all

/-- info: 'TDLean.Constructive.Cx.dsg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsg

/-- info: 'TDLean.Constructive.Cx.dsgTop' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsgTop

/-- info: 'TDLean.Constructive.Cx.dBuild_signs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dBuild_signs

/-- info: 'TDLean.Constructive.Cx.dTop_signs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dTop_signs

/-- info: 'TDLean.Constructive.Cx.dsg_cnt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsg_cnt

/-- info: 'TDLean.Constructive.Cx.dsg_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsg_len

/-- info: 'TDLean.Constructive.Cx.dsg_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsg_V

/-- info: 'TDLean.Constructive.Cx.dsgTop_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsgTop_len

/-- info: 'TDLean.Constructive.Cx.dsgTop_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsgTop_V

/-- info: 'TDLean.Constructive.Cx.SSample.dpts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dpts

/-- info: 'TDLean.Constructive.Cx.SSample.dsigns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dsigns

/-- info: 'TDLean.Constructive.Cx.SSample.dK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dK

/-- info: 'TDLean.Constructive.Cx.SSample.rolle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.rolle

/-- info: 'TDLean.Constructive.Cx.SSample.dsigns_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dsigns_eq

/-- info: 'TDLean.Constructive.Cx.SSample.rolle_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.rolle_len

/-- info: 'TDLean.Constructive.Cx.SSample.rolle_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.rolle_V

/-- info: 'TDLean.Constructive.Cx.SSample.V_le_rolle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.V_le_rolle

/-- info: 'TDLean.Constructive.Cx.SSample.zpts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.zpts

/-- info: 'TDLean.Constructive.Cx.SSample.rolle_zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.rolle_zeros

/-- info: 'TDLean.Constructive.Cx.SSample.rolle_zeros_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.rolle_zeros_len

/-- info: 'TDLean.Constructive.Cx.rolle51_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51_T

/-- info: 'TDLean.Constructive.Cx.rolle51_dK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51_dK

/-- info: 'TDLean.Constructive.Cx.rolle51' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51

/-- info: 'TDLean.Constructive.Cx.rolle51_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51_len

/-- info: 'TDLean.Constructive.Cx.rolle51_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51_V

/-- info: 'TDLean.Constructive.Cx.rolle51_zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51_zeros

/-- info: 'TDLean.Constructive.Cx.rolle51_zeros_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51_zeros_len

/-- info: 'TDLean.Constructive.Cx.rolle51_up_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51_up_len

/-- info: 'TDLean.Constructive.Cx.rolle51_up_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle51_up_V
