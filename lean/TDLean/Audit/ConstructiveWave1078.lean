/-
  TDLean.Audit.ConstructiveWave1078 -- axiom guards for: γ(n) > 0 for every n with an explicit lower bound, and hyperbolic Jensen polynomials imply RH (jg_gam_pos, jensen_rh); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgPos1

/-! ### W1078

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jmA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jmA

/-- info: 'TDLean.Constructive.Cx.jmA2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jmA2

/-- info: 'TDLean.Constructive.Cx.jmA4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jmA4

/-- info: 'TDLean.Constructive.Cx.jmAh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jmAh

/-- info: 'TDLean.Constructive.Cx.jm_negmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_negmul

/-- info: 'TDLean.Constructive.Cx.jm_term_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_term_eqv

/-- info: 'TDLean.Constructive.Cx.jm_shift_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_shift_alg

/-- info: 'TDLean.Constructive.Cx.jm_assoc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_assoc_alg

/-- info: 'TDLean.Constructive.Cx.jm_term_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_term_bd

/-- info: 'TDLean.Constructive.Cx.jmCk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jmCk

/-- info: 'TDLean.Constructive.Cx.jm_mom_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_mom_tail

/-- info: 'TDLean.Constructive.Cx.jmDt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jmDt

/-- info: 'TDLean.Constructive.Cx.jm_dsum_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_dsum_lin

/-- info: 'TDLean.Constructive.Cx.jm_diff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_diff_alg

/-- info: 'TDLean.Constructive.Cx.jm_dsum_ge0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_dsum_ge0

/-- info: 'TDLean.Constructive.Cx.jm_norm_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_norm_mq

/-- info: 'TDLean.Constructive.Cx.jmB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jmB

/-- info: 'TDLean.Constructive.Cx.jm_Dtot_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_Dtot_ge

/-- info: 'TDLean.Constructive.Cx.jm_tm_rec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_tm_rec

/-- info: 'TDLean.Constructive.Cx.jm_jP_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_jP_succ

/-- info: 'TDLean.Constructive.Cx.jm_jb_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_jb_alg

/-- info: 'TDLean.Constructive.Cx.jm_re_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_re_alg

/-- info: 'TDLean.Constructive.Cx.jm_jb_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_jb_eqv

/-- info: 'TDLean.Constructive.Cx.jm_exp2k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_exp2k

/-- info: 'TDLean.Constructive.Cx.jm_inv_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_inv_alg

/-- info: 'TDLean.Constructive.Cx.jm_δ_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_δ_ge

/-- info: 'TDLean.Constructive.Cx.jm_tm_num' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_tm_num

/-- info: 'TDLean.Constructive.Cx.jm_pq_num' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_pq_num

/-- info: 'TDLean.Constructive.Cx.jmLow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jmLow

/-- info: 'TDLean.Constructive.Cx.jm_low_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jm_low_pos

/-- info: 'TDLean.Constructive.Cx.jg_gam_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_gam_low

/-- info: 'TDLean.Constructive.Cx.jg_gam_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_gam_pos

/-- info: 'TDLean.Constructive.Cx.jg_gam_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_gam_nonneg

/-- info: 'TDLean.Constructive.Cx.jg_gam_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jg_gam_all

/-- info: 'TDLean.Constructive.Cx.jensen_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jensen_rh
