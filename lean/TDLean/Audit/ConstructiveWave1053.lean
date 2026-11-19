/-
  TDLean.Audit.ConstructiveWave1053 -- axiom guards for: the Taylor series of ξ′/ξ at s = 1 with explicit remainders (lxd_li, lxd_hconv); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiXid

/-! ### W1053

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lxdStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdStep

/-- info: 'TDLean.Constructive.Cx.lxdV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdV

/-- info: 'TDLean.Constructive.Cx.lxdE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdE

/-- info: 'TDLean.Constructive.Cx.lxdV_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdV_eq

/-- info: 'TDLean.Constructive.Cx.lxd_sum_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_sum_congr

/-- info: 'TDLean.Constructive.Cx.lxdE_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdE_step

/-- info: 'TDLean.Constructive.Cx.lxd_conv_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_conv_alg

/-- info: 'TDLean.Constructive.Cx.lxd_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_conv

/-- info: 'TDLean.Constructive.Cx.lxd_li' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_li

/-- info: 'TDLean.Constructive.Cx.lxdNs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdNs

/-- info: 'TDLean.Constructive.Cx.lxd_liSum_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_liSum_mq

/-- info: 'TDLean.Constructive.Cx.lxd_geo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_geo

/-- info: 'TDLean.Constructive.Cx.lxd_hA1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_hA1

/-- info: 'TDLean.Constructive.Cx.lxd_abs2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_abs2

/-- info: 'TDLean.Constructive.Cx.lxd_abs_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_abs_sub

/-- info: 'TDLean.Constructive.Cx.lxd_bd_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_bd_step

/-- info: 'TDLean.Constructive.Cx.lxd_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_bd

/-- info: 'TDLean.Constructive.Cx.lxd_pq0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_pq0

/-- info: 'TDLean.Constructive.Cx.lxd_hAq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_hAq

/-- info: 'TDLean.Constructive.Cx.lxd_hA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_hA

/-- info: 'TDLean.Constructive.Cx.liSum_nonneg_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_nonneg_norm

/-- info: 'TDLean.Constructive.Cx.lxd_esum_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_esum_diff

/-- info: 'TDLean.Constructive.Cx.lxd_a_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_a_bd

/-- info: 'TDLean.Constructive.Cx.lxd_term_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_term_bd

/-- info: 'TDLean.Constructive.Cx.lxdC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdC

/-- info: 'TDLean.Constructive.Cx.lxd_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_big

/-- info: 'TDLean.Constructive.Cx.lxd_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_small

/-- info: 'TDLean.Constructive.Cx.lxd_xs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_xs

/-- info: 'TDLean.Constructive.Cx.lxdU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdU

/-- info: 'TDLean.Constructive.Cx.lxdDp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdDp

/-- info: 'TDLean.Constructive.Cx.lxdH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdH

/-- info: 'TDLean.Constructive.Cx.lxdH'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdH'

/-- info: 'TDLean.Constructive.Cx.lxdU_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdU_resp

/-- info: 'TDLean.Constructive.Cx.lxdDp_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdDp_resp

/-- info: 'TDLean.Constructive.Cx.lxdH_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdH_resp

/-- info: 'TDLean.Constructive.Cx.lxdH'_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdH'_resp

/-- info: 'TDLean.Constructive.Cx.lxd_db4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_db4

/-- info: 'TDLean.Constructive.Cx.lxdU_db' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdU_db

/-- info: 'TDLean.Constructive.Cx.lxdU_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdU_der

/-- info: 'TDLean.Constructive.Cx.lxd_term_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_term_der

/-- info: 'TDLean.Constructive.Cx.lxd_H_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_H_der

/-- info: 'TDLean.Constructive.Cx.lxd_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_back

/-- info: 'TDLean.Constructive.Cx.lxd_ds6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_ds6

/-- info: 'TDLean.Constructive.Cx.lxd_xid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_xid

/-- info: 'TDLean.Constructive.Cx.lxd_pq_main' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_pq_main

/-- info: 'TDLean.Constructive.Cx.lxd_pq_add' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_pq_add

/-- info: 'TDLean.Constructive.Cx.lxd_geo_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_geo_sum

/-- info: 'TDLean.Constructive.Cx.lxdD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdD

/-- info: 'TDLean.Constructive.Cx.lxdEs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdEs

/-- info: 'TDLean.Constructive.Cx.lxd_esum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_esum_shift

/-- info: 'TDLean.Constructive.Cx.lxd_H'_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_H'_D

/-- info: 'TDLean.Constructive.Cx.lxd_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_dist

/-- info: 'TDLean.Constructive.Cx.lxd_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_prod

/-- info: 'TDLean.Constructive.Cx.lxd_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_pow_le

/-- info: 'TDLean.Constructive.Cx.lxdRho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdRho

/-- info: 'TDLean.Constructive.Cx.lxd_rho_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_rho_nonneg

/-- info: 'TDLean.Constructive.Cx.lxd_term_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_term_le

/-- info: 'TDLean.Constructive.Cx.lxd_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_sum_le

/-- info: 'TDLean.Constructive.Cx.lxd_rho_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_rho_le1

/-- info: 'TDLean.Constructive.Cx.lxd_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_rem

/-- info: 'TDLean.Constructive.Cx.lxdF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxdF

/-- info: 'TDLean.Constructive.Cx.lxd_F_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_F_sum

/-- info: 'TDLean.Constructive.Cx.lxd_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_div

/-- info: 'TDLean.Constructive.Cx.lxd_inv_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_inv_alg

/-- info: 'TDLean.Constructive.Cx.lxd_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_three

/-- info: 'TDLean.Constructive.Cx.lxd_rho_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_rho_q

/-- info: 'TDLean.Constructive.Cx.lxd_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_nat

/-- info: 'TDLean.Constructive.Cx.lxd_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_near

/-- info: 'TDLean.Constructive.Cx.lxd_pqh' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_pqh

/-- info: 'TDLean.Constructive.Cx.lxd_pqh_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_pqh_le

/-- info: 'TDLean.Constructive.Cx.lxd_qfrac' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_qfrac

/-- info: 'TDLean.Constructive.Cx.lxd_C_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_C_nat

/-- info: 'TDLean.Constructive.Cx.lxd_err_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_err_alg

/-- info: 'TDLean.Constructive.Cx.lxd_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_half

/-- info: 'TDLean.Constructive.Cx.lxd_cmul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_cmul

/-- info: 'TDLean.Constructive.Cx.lxd_n64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_n64

/-- info: 'TDLean.Constructive.Cx.lxd_hconv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lxd_hconv
