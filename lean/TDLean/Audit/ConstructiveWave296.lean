/-
  TDLean.Audit.ConstructiveWave296 -- axiom guards for: Constructive ladder -- W296: the zero-free region sigma >= 1 - c/log t (parameter choice: conditions from integer inequalities, logarithmic degree, cubic size condition).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFChoice
import TDLean.Constructive.CxZFDegree
import TDLean.Constructive.CxZFLog
import TDLean.Constructive.CxZFNat

/-! ### Constructive ladder -- W296: the zero-free region sigma >= 1 - c/log t (parameter choice: conditions from integer inequalities, logarithmic degree, cubic size condition)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.kprod_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kprod_succ

/-- info: 'TDLean.Constructive.Cx.invSucc_lt_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invSucc_lt_succ

/-- info: 'TDLean.Constructive.Cx.mqi_eqv_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mqi_eqv_sq

/-- info: 'TDLean.Constructive.Cx.two_e' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_e

/-- info: 'TDLean.Constructive.Cx.condX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.condX

/-- info: 'TDLean.Constructive.Cx.invSucc0_mq1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invSucc0_mq1

/-- info: 'TDLean.Constructive.Cx.condK1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.condK1

/-- info: 'TDLean.Constructive.Cx.condK2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.condK2

/-- info: 'TDLean.Constructive.Cx.qsq_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsq_le

/-- info: 'TDLean.Constructive.Cx.mq_inv_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_inv_nonneg

/-- info: 'TDLean.Constructive.Cx.condC_core' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.condC_core

/-- info: 'TDLean.Constructive.Cx.gMz_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gMz_sq

/-- info: 'TDLean.Constructive.Cx.qbM_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qbM_eqv

/-- info: 'TDLean.Constructive.Cx.qbF_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qbF_eqv

/-- info: 'TDLean.Constructive.Cx.one_e' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_e

/-- info: 'TDLean.Constructive.Cx.blen_le_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_le_of_lt

/-- info: 'TDLean.Constructive.Cx.blen_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_mono

/-- info: 'TDLean.Constructive.Cx.blen_polyB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_polyB

/-- info: 'TDLean.Constructive.Cx.bpD_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpD_eq

/-- info: 'TDLean.Constructive.Cx.degZ_le_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.degZ_le_gen

/-- info: 'TDLean.Constructive.Cx.degZ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.degZ_le

/-- info: 'TDLean.Constructive.Cx.pow_ge_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_ge_cube

/-- info: 'TDLean.Constructive.Cx.cube_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cube_mono

/-- info: 'TDLean.Constructive.Cx.cube_le_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cube_le_pow

/-- info: 'TDLean.Constructive.Cx.pow_blen_pred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_blen_pred

/-- info: 'TDLean.Constructive.Cx.big_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.big_le

/-- info: 'TDLean.Constructive.Cx.DmL_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DmL_le

/-- info: 'TDLean.Constructive.Cx.MmL_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.MmL_le

/-- info: 'TDLean.Constructive.Cx.blen_two_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blen_two_mul

/-- info: 'TDLean.Constructive.Cx.big_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.big_ok

/-- info: 'TDLean.Constructive.Cx.condX2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.condX2

/-- info: 'TDLean.Constructive.Cx.xs_cond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xs_cond

/-- info: 'TDLean.Constructive.Cx.sq_cond' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_cond

/-- info: 'TDLean.Constructive.Cx.kprod_G' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kprod_G

/-- info: 'TDLean.Constructive.Cx.kz_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kz_bound

/-- info: 'TDLean.Constructive.Cx.num_pos_of_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_pos_of_lt

/-- info: 'TDLean.Constructive.Cx.cM_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cM_nonneg

/-- info: 'TDLean.Constructive.Cx.kz_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kz_pos

/-- info: 'TDLean.Constructive.Cx.inv_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_bound

/-- info: 'TDLean.Constructive.Cx.final_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.final_re

/-- info: 'TDLean.Constructive.Cx.zf_log_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zf_log_gen

/-- info: 'TDLean.Constructive.Cx.zero_free_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_free_log

