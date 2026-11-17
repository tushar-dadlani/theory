/-
  TDLean.Audit.PureRealWave500 -- axiom guards for: PureReal H400 (PRamanujan).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamanujan

/-! ### PureReal H400 (PRamanujan)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.zq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq

/-- info: 'TDLean.PureReal.Ram.band' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.band

/-- info: 'TDLean.PureReal.Ram.zeqb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zeqb

/-- info: 'TDLean.PureReal.Ram.zposb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zposb

/-- info: 'TDLean.PureReal.Ram.zeqb_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zeqb_sound

/-- info: 'TDLean.PureReal.Ram.zq_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_eqv

/-- info: 'TDLean.PureReal.Ram.zq_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_mul

/-- info: 'TDLean.PureReal.Ram.zq_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_sub

/-- info: 'TDLean.PureReal.Ram.zq_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_zero

/-- info: 'TDLean.PureReal.Ram.zposb_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zposb_sound

/-- info: 'TDLean.PureReal.Ram.q_mul_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_mul_nonneg

/-- info: 'TDLean.PureReal.Ram.q_neg_nonneg_of_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_neg_nonneg_of_not

/-- info: 'TDLean.PureReal.Ram.q_sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_sq_nonneg

/-- info: 'TDLean.PureReal.Ram.q_nonneg_of_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_nonneg_of_mul

/-- info: 'TDLean.PureReal.Ram.q_le_of_sub_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_le_of_sub_nonneg

/-- info: 'TDLean.PureReal.Ram.dot' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dot

/-- info: 'TDLean.PureReal.Ram.qfA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qfA

/-- info: 'TDLean.PureReal.Ram.qf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qf

/-- info: 'TDLean.PureReal.Ram.hd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.hd

/-- info: 'TDLean.PureReal.Ram.tl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.tl

/-- info: 'TDLean.PureReal.Ram.dot_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dot_nil

/-- info: 'TDLean.PureReal.Ram.dot_cons_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dot_cons_r

/-- info: 'TDLean.PureReal.Ram.qfA_nil_u' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qfA_nil_u

/-- info: 'TDLean.PureReal.Ram.qfA_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qfA_split

/-- info: 'TDLean.PureReal.Ram.qf_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qf_step

/-- info: 'TDLean.PureReal.Ram.schurRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.schurRow

/-- info: 'TDLean.PureReal.Ram.schurRow_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.schurRow_sound

/-- info: 'TDLean.PureReal.Ram.schurRows' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.schurRows

/-- info: 'TDLean.PureReal.Ram.schurRows_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.schurRows_sound

/-- info: 'TDLean.PureReal.Ram.zdivE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zdivE

/-- info: 'TDLean.PureReal.Ram.schurRowC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.schurRowC

/-- info: 'TDLean.PureReal.Ram.schurC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.schurC

/-- info: 'TDLean.PureReal.Ram.listEqb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.listEqb

/-- info: 'TDLean.PureReal.Ram.listEqb_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.listEqb_sound

/-- info: 'TDLean.PureReal.Ram.allZero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.allZero

/-- info: 'TDLean.PureReal.Ram.allZero_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.allZero_sound

/-- info: 'TDLean.PureReal.Ram.psdStep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.psdStep

/-- info: 'TDLean.PureReal.Ram.psdChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.psdChk

/-- info: 'TDLean.PureReal.Ram.step_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.step_pos

/-- info: 'TDLean.PureReal.Ram.step_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.step_zero

/-- info: 'TDLean.PureReal.Ram.psd_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.psd_sound

/-- info: 'TDLean.PureReal.Ram.axpyRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.axpyRow

/-- info: 'TDLean.PureReal.Ram.axpyRow_dot' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.axpyRow_dot

/-- info: 'TDLean.PureReal.Ram.axpyRows' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.axpyRows

/-- info: 'TDLean.PureReal.Ram.axpyRows_qf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.axpyRows_qf

/-- info: 'TDLean.PureReal.Ram.sqTerms' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqTerms

/-- info: 'TDLean.PureReal.Ram.addAll' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.addAll

/-- info: 'TDLean.PureReal.Ram.addAll_qf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.addAll_qf

/-- info: 'TDLean.PureReal.Ram.zerosZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zerosZ

/-- info: 'TDLean.PureReal.Ram.onesZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.onesZ

/-- info: 'TDLean.PureReal.Ram.unitsZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.unitsZ

/-- info: 'TDLean.PureReal.Ram.sumQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sumQ

/-- info: 'TDLean.PureReal.Ram.sqSum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqSum

/-- info: 'TDLean.PureReal.Ram.dot_zeros' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dot_zeros

/-- info: 'TDLean.PureReal.Ram.dot_ones' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dot_ones

/-- info: 'TDLean.PureReal.Ram.sqTerms_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqTerms_shift

/-- info: 'TDLean.PureReal.Ram.sqTerms_units' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqTerms_units

/-- info: 'TDLean.PureReal.Ram.countN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.countN

/-- info: 'TDLean.PureReal.Ram.rowFrom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.rowFrom

/-- info: 'TDLean.PureReal.Ram.adjRows' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.adjRows

/-- info: 'TDLean.PureReal.Ram.applyA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.applyA

/-- info: 'TDLean.PureReal.Ram.Ramanujan' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.Ramanujan

/-- info: 'TDLean.PureReal.Ram.sqSum_applyA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqSum_applyA

/-- info: 'TDLean.PureReal.Ram.ramM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ramM

/-- info: 'TDLean.PureReal.Ram.qf_ramM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qf_ramM

/-- info: 'TDLean.PureReal.Ram.ram_of_psd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ram_of_psd

/-- info: 'TDLean.PureReal.Ram.ramChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ramChk

/-- info: 'TDLean.PureReal.Ram.ramChk_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ramChk_sound

/-- info: 'TDLean.PureReal.Ram.matEqb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.matEqb

/-- info: 'TDLean.PureReal.Ram.matEqb_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.matEqb_sound

/-- info: 'TDLean.PureReal.Ram.ram_of_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ram_of_two

/-- info: 'TDLean.PureReal.Ram.psdRun' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.psdRun

/-- info: 'TDLean.PureReal.Ram.psdRun_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.psdRun_sound

/-- info: 'TDLean.PureReal.Ram.runChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.runChk

/-- info: 'TDLean.PureReal.Ram.runChk_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.runChk_sound

/-- info: 'TDLean.PureReal.Ram.allLen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.allLen

/-- info: 'TDLean.PureReal.Ram.regChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.regChk

/-- info: 'TDLean.PureReal.Ram.allLt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.allLt

/-- info: 'TDLean.PureReal.Ram.getRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.getRow

/-- info: 'TDLean.PureReal.Ram.symRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.symRow

/-- info: 'TDLean.PureReal.Ram.symAux' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.symAux

/-- info: 'TDLean.PureReal.Ram.symChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.symChk
