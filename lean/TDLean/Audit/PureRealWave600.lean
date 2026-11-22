/-
  TDLean.Audit.PureRealWave600 -- axiom guards for: the curve Weil flow is positive, by Hasse; move 20.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PCurveFlowPos

/-! ### the curve Weil flow is positive, by Hasse; move 20

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.CurveFlow.sq_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.sq_nonneg

/-- info: 'TDLean.PureReal.CurveFlow.sub_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.sub_nonneg

/-- info: 'TDLean.PureReal.CurveFlow.le_of_sub_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.le_of_sub_nonneg

/-- info: 'TDLean.PureReal.CurveFlow.cancel2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.cancel2

/-- info: 'TDLean.PureReal.CurveFlow.lt_of_le_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.lt_of_le_succ

/-- info: 'TDLean.PureReal.CurveFlow.le_succ_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.le_succ_of_lt

/-- info: 'TDLean.PureReal.CurveFlow.one_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.one_nonneg

/-- info: 'TDLean.PureReal.CurveFlow.curve_flow_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.curve_flow_nonneg

/-- info: 'TDLean.PureReal.CurveFlow.dneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.dneg

/-- info: 'TDLean.PureReal.CurveFlow.fq_dneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.fq_dneg

/-- info: 'TDLean.PureReal.CurveFlow.curve_flow_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.curve_flow_neg

/-- info: 'TDLean.PureReal.CurveFlow.curve_flow_pos_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.curve_flow_pos_iff

/-- info: 'TDLean.PureReal.CurveFlow.trace' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.trace

/-- info: 'TDLean.PureReal.CurveFlow.sq_dist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.sq_dist

/-- info: 'TDLean.PureReal.CurveFlow.trace_sq_le_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.trace_sq_le_iff

/-- info: 'TDLean.PureReal.CurveFlow.curve_flow_iff_hasse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.curve_flow_iff_hasse

/-- info: 'TDLean.PureReal.CurveFlow.curve_flow_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CurveFlow.curve_flow_pos
