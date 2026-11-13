/-
  TDLean.Audit.ConstructiveWave770 -- axiom guards for: sign changes of a real function on the critical line are at most the zeros of its entire function,
  and the bridge for the derivative: for any `Cx.LineFn` with a start datum and count data `Cx.CData`
  (boundary lower bound and winding number `2πi·N`, both hypotheses), a certified sign sample has `V ≤ N`
  (`Cx.LSample.le_count`, via `Cx.lv_gap_pn`: opposite certified strict signs force a gap, by a decidable
  rational case split); the Rolle sample of `Ξ′` is such a sample (`Cx.SSample.dsample`), so `V′ ≤ N′`
  (`Cx.SSample.rolle_count`) for any count data of `ξ′`, and `V − 1` exact zeros of `ξ′` on the line with no
  count data (`Cx.SSample.dzeros`; nineteen below height 51.5, `Cx.xid_zeros51`); the deficit identity
  `D′ + N = D + 1 + N′` (`Cx.SSample.ddeficit_eq`) is arithmetic. No count data for `ξ′` is constructed, so
  `N′` is not computed; Speiser's theorem is not proved; not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLineCount
import TDLean.Constructive.CxRolleCount
import TDLean.Constructive.CxRolleCount51

/-! ### W770

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.CData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CData

/-- info: 'TDLean.Constructive.Cx.wl_im_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_im_lo

/-- info: 'TDLean.Constructive.Cx.wl_im_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_im_hi

/-- info: 'TDLean.Constructive.Cx.wl_gaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_gaps

/-- info: 'TDLean.Constructive.Cx.LChg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg

/-- info: 'TDLean.Constructive.Cx.LChg.γ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg.γ

/-- info: 'TDLean.Constructive.Cx.LChg.f0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg.f0

/-- info: 'TDLean.Constructive.Cx.LChg.lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg.lo

/-- info: 'TDLean.Constructive.Cx.LChg.hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg.hi

/-- info: 'TDLean.Constructive.Cx.LChg.zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg.zero

/-- info: 'TDLean.Constructive.Cx.LChg.gaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg.gaps

/-- info: 'TDLean.Constructive.Cx.LChg.zpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg.zpt

/-- info: 'TDLean.Constructive.Cx.LChg.zpt_z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LChg.zpt_z

/-- info: 'TDLean.Constructive.Cx.LList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList

/-- info: 'TDLean.Constructive.Cx.LList.pts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList.pts

/-- info: 'TDLean.Constructive.Cx.LList.pts_z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList.pts_z

/-- info: 'TDLean.Constructive.Cx.LList.pts_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList.pts_zero

/-- info: 'TDLean.Constructive.Cx.LList.pts_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList.pts_apart

/-- info: 'TDLean.Constructive.Cx.LList.le_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList.le_count

/-- info: 'TDLean.Constructive.Cx.LList.zeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LList.zeros

/-- info: 'TDLean.Constructive.Cx.FW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FW

/-- info: 'TDLean.Constructive.Cx.FSg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FSg

/-- info: 'TDLean.Constructive.Cx.lvG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lvG

/-- info: 'TDLean.Constructive.Cx.lv_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lv_uc

/-- info: 'TDLean.Constructive.Cx.q_inv_not_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_inv_not_le

/-- info: 'TDLean.Constructive.Cx.q_sub_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_sub_nonpos

/-- info: 'TDLean.Constructive.Cx.q_add_of_le_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_add_of_le_sub

/-- info: 'TDLean.Constructive.Cx.lv_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lv_close

/-- info: 'TDLean.Constructive.Cx.lv_gap_pn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lv_gap_pn

/-- info: 'TDLean.Constructive.Cx.lv_gap_np' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lv_gap_np

/-- info: 'TDLean.Constructive.Cx.LPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LPt

/-- info: 'TDLean.Constructive.Cx.LOk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LOk

/-- info: 'TDLean.Constructive.Cx.LWf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LWf

/-- info: 'TDLean.Constructive.Cx.LOk.wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LOk.wf

/-- info: 'TDLean.Constructive.Cx.LPt.wpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LPt.wpos

/-- info: 'TDLean.Constructive.Cx.LPt.wneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LPt.wneg

/-- info: 'TDLean.Constructive.Cx.LPt.npos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LPt.npos

/-- info: 'TDLean.Constructive.Cx.LPt.nneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LPt.nneg

/-- info: 'TDLean.Constructive.Cx.LPt.nlo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LPt.nlo

/-- info: 'TDLean.Constructive.Cx.LAbove' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LAbove

/-- info: 'TDLean.Constructive.Cx.LAbove.nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LAbove.nil

/-- info: 'TDLean.Constructive.Cx.LAbove.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LAbove.mono

/-- info: 'TDLean.Constructive.Cx.LAbove.consS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LAbove.consS

/-- info: 'TDLean.Constructive.Cx.LAbove.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LAbove.cons

/-- info: 'TDLean.Constructive.Cx.LAbove.toLList' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LAbove.toLList

/-- info: 'TDLean.Constructive.Cx.lvBuild' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lvBuild

/-- info: 'TDLean.Constructive.Cx.lvTop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lvTop

/-- info: 'TDLean.Constructive.Cx.LSample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LSample

/-- info: 'TDLean.Constructive.Cx.LSample.signs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LSample.signs

/-- info: 'TDLean.Constructive.Cx.LSample.llist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LSample.llist

/-- info: 'TDLean.Constructive.Cx.LSample.le_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LSample.le_count

/-- info: 'TDLean.Constructive.Cx.MOk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MOk

/-- info: 'TDLean.Constructive.Cx.dBuild_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dBuild_m

/-- info: 'TDLean.Constructive.Cx.dTop_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dTop_m

/-- info: 'TDLean.Constructive.Cx.Alt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Alt

/-- info: 'TDLean.Constructive.Cx.dBuild_alt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dBuild_alt

/-- info: 'TDLean.Constructive.Cx.dTop_alt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dTop_alt

/-- info: 'TDLean.Constructive.Cx.dg_fsg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dg_fsg

/-- info: 'TDLean.Constructive.Cx.dg_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dg_abs

/-- info: 'TDLean.Constructive.Cx.dg_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dg_gap

/-- info: 'TDLean.Constructive.Cx.alt_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alt_ok

/-- info: 'TDLean.Constructive.Cx.alt_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alt_wf

/-- info: 'TDLean.Constructive.Cx.SSample.dpts_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dpts_m

/-- info: 'TDLean.Constructive.Cx.SSample.dpts_alt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dpts_alt

/-- info: 'TDLean.Constructive.Cx.SSample.dpts_wf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dpts_wf

/-- info: 'TDLean.Constructive.Cx.SSample.dsample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dsample

/-- info: 'TDLean.Constructive.Cx.SSample.dsample_signs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dsample_signs

/-- info: 'TDLean.Constructive.Cx.SSample.dstart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dstart

/-- info: 'TDLean.Constructive.Cx.SSample.rolle_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.rolle_count

/-- info: 'TDLean.Constructive.Cx.SSample.dzeros' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.dzeros

/-- info: 'TDLean.Constructive.Cx.SSample.V_le_dcount' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.V_le_dcount

/-- info: 'TDLean.Constructive.Cx.SSample.ddeficit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.ddeficit

/-- info: 'TDLean.Constructive.Cx.SSample.ddeficit_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.ddeficit_add

/-- info: 'TDLean.Constructive.Cx.SSample.ddeficit_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.ddeficit_eq

/-- info: 'TDLean.Constructive.Cx.SSample.ddeficit_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.ddeficit_le

/-- info: 'TDLean.Constructive.Cx.SSample.count_of_deficit_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.SSample.count_of_deficit_zero

/-- info: 'TDLean.Constructive.Cx.xid_zeros51' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_zeros51

/-- info: 'TDLean.Constructive.Cx.xid_count51' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_count51

/-- info: 'TDLean.Constructive.Cx.xid_deficit51' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_deficit51

/-- info: 'TDLean.Constructive.Cx.xid_deficit51_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_deficit51_le
