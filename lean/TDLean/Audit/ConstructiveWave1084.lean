/-
  TDLean.Audit.ConstructiveWave1084 -- axiom guards for: the Turán inequality at n = 1 and turan_all from log-concavity (turan_one, turan_all_of); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgTurOne

/-! ### W1084

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jn_der0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_der0

/-- info: 'TDLean.Constructive.Cx.jn_at0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_at0

/-- info: 'TDLean.Constructive.Cx.jn_rec_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_rec_alg

/-- info: 'TDLean.Constructive.Cx.jn_rec0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_rec0

/-- info: 'TDLean.Constructive.Cx.jn_beta_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_beta_alg

/-- info: 'TDLean.Constructive.Cx.jn_beta0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_beta0

/-- info: 'TDLean.Constructive.Cx.jnX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jnX

/-- info: 'TDLean.Constructive.Cx.jn_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_term

/-- info: 'TDLean.Constructive.Cx.jn_dsum_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_dsum_sub

/-- info: 'TDLean.Constructive.Cx.jn_BP0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_BP0

/-- info: 'TDLean.Constructive.Cx.jn_q_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_q_le

/-- info: 'TDLean.Constructive.Cx.jn_tail_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_tail_alg

/-- info: 'TDLean.Constructive.Cx.jn_x_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_x_tail

/-- info: 'TDLean.Constructive.Cx.jn_B0_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_B0_nonneg

/-- info: 'TDLean.Constructive.Cx.jn_BP0_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_BP0_nonneg

/-- info: 'TDLean.Constructive.Cx.jn_X_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_X_nonneg

/-- info: 'TDLean.Constructive.Cx.jn_cnv1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_cnv1

/-- info: 'TDLean.Constructive.Cx.jn_g0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_g0_alg

/-- info: 'TDLean.Constructive.Cx.jn_gam0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_gam0

/-- info: 'TDLean.Constructive.Cx.jn_eL_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_eL_alg

/-- info: 'TDLean.Constructive.Cx.jn_eR_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_eR_alg

/-- info: 'TDLean.Constructive.Cx.jn_q0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_q0

/-- info: 'TDLean.Constructive.Cx.jn_q1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jn_q1

/-- info: 'TDLean.Constructive.Cx.turan_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turan_one

/-- info: 'TDLean.Constructive.Cx.turan_all_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turan_all_of
