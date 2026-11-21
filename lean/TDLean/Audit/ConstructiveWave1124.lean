/-
  TDLean.Audit.ConstructiveWave1124 -- axiom guards for: the fixed-mesh Weil form at d = 1 and RH ⇒ every section is positive semi-definite (qM, meshT, rh_mesh_psd); Move 16 H1

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMeshRH

/-! ### W1124

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qM

/-- info: 'TDLean.Constructive.Cx.mdist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mdist

/-- info: 'TDLean.Constructive.Cx.meshRowL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.meshRowL

/-- info: 'TDLean.Constructive.Cx.meshTL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.meshTL

/-- info: 'TDLean.Constructive.Cx.meshT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.meshT

/-- info: 'TDLean.Constructive.Cx.qsCos_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_resp

/-- info: 'TDLean.Constructive.Cx.qSh_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qSh_resp

/-- info: 'TDLean.Constructive.Cx.qM_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qM_zero

/-- info: 'TDLean.Constructive.Cx.mq1_cIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq1_cIm

/-- info: 'TDLean.Constructive.Cx.mq1_ncIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq1_ncIm

/-- info: 'TDLean.Constructive.Cx.qsCos_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_one

/-- info: 'TDLean.Constructive.Cx.qM_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qM_one

/-- info: 'TDLean.Constructive.Cx.wZm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wZm

/-- info: 'TDLean.Constructive.Cx.wRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wRow

/-- info: 'TDLean.Constructive.Cx.wQF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wQF

/-- info: 'TDLean.Constructive.Cx.wZm_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wZm_val

/-- info: 'TDLean.Constructive.Cx.mesh_lin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mesh_lin_alg

/-- info: 'TDLean.Constructive.Cx.wRow_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wRow_val

/-- info: 'TDLean.Constructive.Cx.wQF_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wQF_val

/-- info: 'TDLean.Constructive.Cx.ml_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ml_im

/-- info: 'TDLean.Constructive.Cx.ml_im'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ml_im'

/-- info: 'TDLean.Constructive.Cx.ml_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ml_exp

/-- info: 'TDLean.Constructive.Cx.qsCos_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsCos_line

/-- info: 'TDLean.Constructive.Cx.hS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hS

/-- info: 'TDLean.Constructive.Cx.hS_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hS_eqv

/-- info: 'TDLean.Constructive.Cx.hS_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hS_nonneg

/-- info: 'TDLean.Constructive.Cx.kc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kc

/-- info: 'TDLean.Constructive.Cx.cn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cn

/-- info: 'TDLean.Constructive.Cx.sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sn

/-- info: 'TDLean.Constructive.Cx.kc_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kc_up

/-- info: 'TDLean.Constructive.Cx.kc_dn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kc_dn

/-- info: 'TDLean.Constructive.Cx.kc_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kc_split

/-- info: 'TDLean.Constructive.Cx.Cs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Cs

/-- info: 'TDLean.Constructive.Cx.Sn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Sn

/-- info: 'TDLean.Constructive.Cx.row_split_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.row_split_alg

/-- info: 'TDLean.Constructive.Cx.row_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.row_split

/-- info: 'TDLean.Constructive.Cx.wz_line_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wz_line_alg

/-- info: 'TDLean.Constructive.Cx.lin_line_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_line_alg

/-- info: 'TDLean.Constructive.Cx.ofR_mul_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mul_ofR

/-- info: 'TDLean.Constructive.Cx.qAdm_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qAdm_line

/-- info: 'TDLean.Constructive.Cx.wRow_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wRow_line

/-- info: 'TDLean.Constructive.Cx.qf_split_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_split_alg

/-- info: 'TDLean.Constructive.Cx.qf_zero_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qf_zero_alg

/-- info: 'TDLean.Constructive.Cx.wQF_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wQF_line

/-- info: 'TDLean.Constructive.Cx.wQF_linePos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wQF_linePos

/-- info: 'TDLean.Constructive.Cx.rh_mesh_psd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_mesh_psd
