/-
  TDLean.Audit.PureRealWave599 -- axiom guards for: the lattice Weil flow of an elliptic curve; move 20.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PCurveFlow

/-! ### the lattice Weil flow of an elliptic curve; move 20

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.CurveFlow.tr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.tr

/-- info: 'TDLean.PureReal.CurveFlow.pw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.pw

/-- info: 'TDLean.PureReal.CurveFlow.ker' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.ker

/-- info: 'TDLean.PureReal.CurveFlow.sumN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.sumN

/-- info: 'TDLean.PureReal.CurveFlow.fq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.fq

/-- info: 'TDLean.PureReal.CurveFlow.shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.shift

/-- info: 'TDLean.PureReal.CurveFlow.ker_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.ker_symm

/-- info: 'TDLean.PureReal.CurveFlow.ker_diag_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.ker_diag_r

/-- info: 'TDLean.PureReal.CurveFlow.ker_diag_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.ker_diag_l

/-- info: 'TDLean.PureReal.CurveFlow.red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.red

/-- info: 'TDLean.PureReal.CurveFlow.bf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.bf

/-- info: 'TDLean.PureReal.CurveFlow.bf_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.bf_step

/-- info: 'TDLean.PureReal.CurveFlow.bf_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.bf_symm

/-- info: 'TDLean.PureReal.CurveFlow.tr_red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.tr_red

/-- info: 'TDLean.PureReal.CurveFlow.ker_bf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.ker_bf

/-- info: 'TDLean.PureReal.CurveFlow.fU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.fU

/-- info: 'TDLean.PureReal.CurveFlow.fV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.fV

/-- info: 'TDLean.PureReal.CurveFlow.sum_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.sum_step

/-- info: 'TDLean.PureReal.CurveFlow.inner_bf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.inner_bf

/-- info: 'TDLean.PureReal.CurveFlow.sumN_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.sumN_congr

/-- info: 'TDLean.PureReal.CurveFlow.outer_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.outer_step

/-- info: 'TDLean.PureReal.CurveFlow.outer_bf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.outer_bf

/-- info: 'TDLean.PureReal.CurveFlow.fq_bf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.fq_bf

/-- info: 'TDLean.PureReal.CurveFlow.curve_flow_rank2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.curve_flow_rank2

/-- info: 'TDLean.PureReal.CurveFlow.curve_flow_sos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.curve_flow_sos

/-- info: 'TDLean.PureReal.CurveFlow.fU_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.fU_shift

/-- info: 'TDLean.PureReal.CurveFlow.fV_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.fV_shift

/-- info: 'TDLean.PureReal.CurveFlow.fq_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.fq_shift
