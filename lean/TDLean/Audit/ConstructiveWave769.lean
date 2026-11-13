/-
  TDLean.Audit.ConstructiveWave769 -- axiom guards for: lower bounds of an entire function travel, and a real function on the critical line that comes from
  an entire function: the Taylor representation, one step and a chain of steps for any `Cx.Ent`
  (`Cx.Ent.rep`, `Cx.Ent.step`, `Cx.Ent.chain_inv`); `Cx.LineFn` (`|f(t)| ≤ ‖F(¼ + it/2)‖ ≤ 2|f(t)|` with a
  modulus), a starting datum `Cx.LStart` (one rational point where `f ≠ 0`), the chain along the line
  (`Cx.LineFn.chain`), local non-vanishing on every interval (`Cx.LineFn.locNZ`), and a sign change of `f` as an
  exact zero of `f` and of `F` on the line (`Cx.LineFn.sgnZero_spec`, `Cx.LineFn.sgnZero_F`); instances
  `Cx.xidLine` (Ξ′ with ξ′) and `Cx.xiLine`; `Cx.xid_sgn_zero`. Infrastructure for counting zeros of ξ′; the
  starting datum is a hypothesis; no zero of ξ′ is counted

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEntStep
import TDLean.Constructive.CxLineFn

/-! ### W769

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.nD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nD

/-- info: 'TDLean.Constructive.Cx.nΘ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nΘ

/-- info: 'TDLean.Constructive.Cx.nHh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nHh

/-- info: 'TDLean.Constructive.Cx.nH' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nH

/-- info: 'TDLean.Constructive.Cx.nE' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nE

/-- info: 'TDLean.Constructive.Cx.nR' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nR

/-- info: 'TDLean.Constructive.Cx.nΛ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nΛ

/-- info: 'TDLean.Constructive.Cx.nη' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nη

/-- info: 'TDLean.Constructive.Cx.nHh_ge_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nHh_ge_n

/-- info: 'TDLean.Constructive.Cx.nHh_ge_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nHh_ge_T

/-- info: 'TDLean.Constructive.Cx.nHh_ge_X' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nHh_ge_X

/-- info: 'TDLean.Constructive.Cx.Ent.uc_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.uc_ds

/-- info: 'TDLean.Constructive.Cx.Ent.bd_ds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.bd_ds

/-- info: 'TDLean.Constructive.Cx.Ent.tc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.tc

/-- info: 'TDLean.Constructive.Cx.Ent.tc_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.tc_bd

/-- info: 'TDLean.Constructive.Cx.Ent.rep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.rep

/-- info: 'TDLean.Constructive.Cx.Ent.sN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.sN

/-- info: 'TDLean.Constructive.Cx.Ent.sKx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.sKx

/-- info: 'TDLean.Constructive.Cx.Ent.sPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.sPt

/-- info: 'TDLean.Constructive.Cx.Ent.sLev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.sLev

/-- info: 'TDLean.Constructive.Cx.Ent.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.step

/-- info: 'TDLean.Constructive.Cx.Ent.chPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.chPt

/-- info: 'TDLean.Constructive.Cx.Ent.chain_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.chain_inv

/-- info: 'TDLean.Constructive.Cx.LineFn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn

/-- info: 'TDLean.Constructive.Cx.LStart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LStart

/-- info: 'TDLean.Constructive.Cx.qBd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qBd

/-- info: 'TDLean.Constructive.Cx.q_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_abs

/-- info: 'TDLean.Constructive.Cx.q_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_ball

/-- info: 'TDLean.Constructive.Cx.wLine_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_ofQ

/-- info: 'TDLean.Constructive.Cx.wLine_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_sub

/-- info: 'TDLean.Constructive.Cx.lM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lM

/-- info: 'TDLean.Constructive.Cx.lD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lD

/-- info: 'TDLean.Constructive.Cx.lτ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lτ

/-- info: 'TDLean.Constructive.Cx.lD_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lD_le

/-- info: 'TDLean.Constructive.Cx.lD_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lD_ge

/-- info: 'TDLean.Constructive.Cx.lτ_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lτ_diff

/-- info: 'TDLean.Constructive.Cx.lτ_diff'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lτ_diff'

/-- info: 'TDLean.Constructive.Cx.lτ_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lτ_zero

/-- info: 'TDLean.Constructive.Cx.lτ_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lτ_end

/-- info: 'TDLean.Constructive.Cx.lC_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lC_step

/-- info: 'TDLean.Constructive.Cx.half_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_low

/-- info: 'TDLean.Constructive.Cx.LineFn.lCh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.lCh

/-- info: 'TDLean.Constructive.Cx.LineFn.lQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.lQ

/-- info: 'TDLean.Constructive.Cx.LineFn.lK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.lK

/-- info: 'TDLean.Constructive.Cx.LineFn.chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.chain

/-- info: 'TDLean.Constructive.Cx.LineFn.fX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.fX

/-- info: 'TDLean.Constructive.Cx.LineFn.fN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.fN

/-- info: 'TDLean.Constructive.Cx.LineFn.fk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.fk

/-- info: 'TDLean.Constructive.Cx.LineFn.fHh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.fHh

/-- info: 'TDLean.Constructive.Cx.LineFn.fPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.fPt

/-- info: 'TDLean.Constructive.Cx.LineFn.fLev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.fLev

/-- info: 'TDLean.Constructive.Cx.LineFn.final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.final

/-- info: 'TDLean.Constructive.Cx.LineFn.locNZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.locNZ

/-- info: 'TDLean.Constructive.Cx.LineFn.locNZ'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.locNZ'

/-- info: 'TDLean.Constructive.Cx.FChg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FChg

/-- info: 'TDLean.Constructive.Cx.fc_inv_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fc_inv_up

/-- info: 'TDLean.Constructive.Cx.fc_inv_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fc_inv_dn

/-- info: 'TDLean.Constructive.Cx.LineFn.sgnZero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.sgnZero

/-- info: 'TDLean.Constructive.Cx.LineFn.sgnZero_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.sgnZero_spec

/-- info: 'TDLean.Constructive.Cx.LineFn.zero_F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.zero_F

/-- info: 'TDLean.Constructive.Cx.LineFn.sgnZero_F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LineFn.sgnZero_F

/-- info: 'TDLean.Constructive.Cx.xidLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xidLine

/-- info: 'TDLean.Constructive.Cx.xiLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiLine

/-- info: 'TDLean.Constructive.Cx.xid_sgn_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xid_sgn_zero
