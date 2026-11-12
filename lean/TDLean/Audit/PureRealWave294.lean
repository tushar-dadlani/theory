/-
  TDLean.Audit.PureRealWave294 -- axiom guards for: SV2: sign changes of finite lists of rationals (discrete Rolle, iterated differences, moving averages).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.SignVarQ

/-! ### SV2: sign changes of finite lists of rationals (discrete Rolle, iterated differences, moving averages)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.sgn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sgn

/-- info: 'TDLean.PureReal.Q.sgn_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sgn_nn

/-- info: 'TDLean.PureReal.Q.nn_of_sgn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.nn_of_sgn

/-- info: 'TDLean.PureReal.Q.sgn_np' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sgn_np

/-- info: 'TDLean.PureReal.Q.np_of_sgn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.np_of_sgn

/-- info: 'TDLean.PureReal.Q.neg_nonneg_of_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_nonneg_of_le

/-- info: 'TDLean.PureReal.Q.sgn_btw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sgn_btw

/-- info: 'TDLean.PureReal.Q.signs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.signs

/-- info: 'TDLean.PureReal.Q.diffs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.diffs

/-- info: 'TDLean.PureReal.Q.delta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.delta

/-- info: 'TDLean.PureReal.Q.deltaK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.deltaK

/-- info: 'TDLean.PureReal.Q.avgs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.avgs

/-- info: 'TDLean.PureReal.Q.one_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.one_nonneg

/-- info: 'TDLean.PureReal.Q.run_diffs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.run_diffs

/-- info: 'TDLean.PureReal.Q.avg_avgs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.avg_avgs

/-- info: 'TDLean.PureReal.Q.rolle' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.rolle

/-- info: 'TDLean.PureReal.Q.rolle_delta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.rolle_delta

/-- info: 'TDLean.PureReal.Q.rolle_iter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.rolle_iter

/-- info: 'TDLean.PureReal.Q.var_le_of_delta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.var_le_of_delta

/-- info: 'TDLean.PureReal.Q.vd_avgs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.vd_avgs

/-- info: 'TDLean.PureReal.Q.signs_sublist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.signs_sublist

/-- info: 'TDLean.PureReal.Q.V_sublist_signs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.V_sublist_signs
