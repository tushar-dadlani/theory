/-
  TDLean.Audit.ConstructiveWave280b -- axiom guards for: Constructive ladder --
  W280 part 2: the cubic remainder of a theta term and the second-order midpoint rule

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMidpoint2

/-- info: 'TDLean.Constructive.Cx.ps2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ps2_alg

/-- info: 'TDLean.Constructive.Cx.exp_rem2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_rem2

/-- info: 'TDLean.Constructive.Cx.rexp_rem2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rexp_rem2

/-- info: 'TDLean.Constructive.Cx.th_cub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.th_cub_alg

/-- info: 'TDLean.Constructive.Cx.normMulB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normMulB

/-- info: 'TDLean.Constructive.Cx.normAddB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normAddB

/-- info: 'TDLean.Constructive.Cx.normNegB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normNegB

/-- info: 'TDLean.Constructive.Cx.cube_le_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cube_le_of

/-- info: 'TDLean.Constructive.Cx.cubK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cubK

/-- info: 'TDLean.Constructive.Cx.cub_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cub_rem

/-- info: 'TDLean.Constructive.Cx.sqG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sqG

/-- info: 'TDLean.Constructive.Cx.cubG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cubG

/-- info: 'TDLean.Constructive.Cx.cub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cub_alg

/-- info: 'TDLean.Constructive.Cx.sq_diff_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_diff_alg

/-- info: 'TDLean.Constructive.Cx.cub_ends_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cub_ends_alg

/-- info: 'TDLean.Constructive.Cx.sq_zero_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_zero_alg

/-- info: 'TDLean.Constructive.Cx.abs_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_sub_le

/-- info: 'TDLean.Constructive.Cx.cubG_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cubG_deriv

/-- info: 'TDLean.Constructive.Cx.uci_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_sq

/-- info: 'TDLean.Constructive.Cx.sqG_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sqG_respects

/-- info: 'TDLean.Constructive.Cx.cubG_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cubG_respects

/-- info: 'TDLean.Constructive.Cx.intI_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_sq

/-- info: 'TDLean.Constructive.Cx.mid2_rem_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mid2_rem_alg

/-- info: 'TDLean.Constructive.Cx.mid2_end_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mid2_end_alg

/-- info: 'TDLean.Constructive.Cx.add_zero_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.add_zero_r

/-- info: 'TDLean.Constructive.Cx.mul_zero_r' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_zero_r

/-- info: 'TDLean.Constructive.Cx.midpt2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.midpt2
