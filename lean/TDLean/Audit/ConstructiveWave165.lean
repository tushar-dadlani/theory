/-
  TDLean.Audit.ConstructiveWave165 -- axiom guards for: Constructive ladder --
  logarithms of nonzero complex numbers and exact roots

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRoot

/-- info: 'TDLean.Constructive.R.lower_seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lower_seq

/-- info: 'TDLean.Constructive.R.upper_seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.upper_seq

/-- info: 'TDLean.Constructive.Cx.quad' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quad

/-- info: 'TDLean.Constructive.Cx.rotC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rotC

/-- info: 'TDLean.Constructive.Cx.phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase

/-- info: 'TDLean.Constructive.Cx.rot_re0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_re0

/-- info: 'TDLean.Constructive.Cx.rot_re1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_re1

/-- info: 'TDLean.Constructive.Cx.rot_re2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_re2

/-- info: 'TDLean.Constructive.Cx.rot_re3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_re3

/-- info: 'TDLean.Constructive.Cx.q_e4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_e4

/-- info: 'TDLean.Constructive.Cx.q_e1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_e1

/-- info: 'TDLean.Constructive.Cx.e8_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e8_pos

/-- info: 'TDLean.Constructive.Cx.qnot_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qnot_le

/-- info: 'TDLean.Constructive.Cx.quad_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.quad_spec

/-- info: 'TDLean.Constructive.Cx.r1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.r1_alg

/-- info: 'TDLean.Constructive.Cx.r0_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.r0_alg

/-- info: 'TDLean.Constructive.Cx.rm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_alg

/-- info: 'TDLean.Constructive.Cx.r10_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.r10_alg

/-- info: 'TDLean.Constructive.Cx.ri_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ri_alg

/-- info: 'TDLean.Constructive.Cx.ra_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ra_alg

/-- info: 'TDLean.Constructive.Cx.rw_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rw_alg

/-- info: 'TDLean.Constructive.Cx.ph3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ph3_alg

/-- info: 'TDLean.Constructive.Cx.eI_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eI_half

/-- info: 'TDLean.Constructive.Cx.eI_pi_neg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eI_pi_neg1

/-- info: 'TDLean.Constructive.Cx.phase_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phase_rot

/-- info: 'TDLean.Constructive.Cx.glog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.glog

/-- info: 'TDLean.Constructive.Cx.exp_glog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_glog

/-- info: 'TDLean.Constructive.Cx.pz_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pz_alg

/-- info: 'TDLean.Constructive.Cx.ps_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps_alg

/-- info: 'TDLean.Constructive.Cx.pr_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pr_alg

/-- info: 'TDLean.Constructive.Cx.pow_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_exp

/-- info: 'TDLean.Constructive.Cx.croot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.croot

/-- info: 'TDLean.Constructive.Cx.croot_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.croot_pow

/-- info: 'TDLean.Constructive.Cx.normSq_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_pow
