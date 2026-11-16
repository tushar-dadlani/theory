/-
  TDLean.Audit.PureRealWave437 -- axiom guards for: PureReal H337 (CRgtWeightL308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRgtWeightL308

/-! ### PureReal H337 (CRgtWeightL308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.vp_clamp_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp_clamp_eqv

/-- info: 'TDLean.PureReal.C.rgt_int_subL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rgt_int_subL

/-- info: 'TDLean.PureReal.C.rgt_weighted_bdL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rgt_weighted_bdL

/-- info: 'TDLean.PureReal.C.w_lin_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.w_lin_alg

/-- info: 'TDLean.PureReal.C.w_diff_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.w_diff_bd
