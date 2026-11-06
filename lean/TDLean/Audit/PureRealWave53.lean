/-
  TDLean.Audit.PureRealWave53 -- axiom guards for: H15: preparations for the Cauchy integral formula.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CCauchyPrep

/-! ### H15: preparations for the Cauchy integral formula

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.ducL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ducL

/-- info: 'TDLean.PureReal.C.ducR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ducR

/-- info: 'TDLean.PureReal.C.duc_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.duc_alg

/-- info: 'TDLean.PureReal.C.diff_alg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.diff_alg'

/-- info: 'TDLean.PureReal.C.shift_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.shift_sub

/-- info: 'TDLean.PureReal.C.int01_bound_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01_bound_q

/-- info: 'TDLean.PureReal.C.deriv_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.deriv_lip

/-- info: 'TDLean.PureReal.C.deriv_ucF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.deriv_ucF

/-- info: 'TDLean.PureReal.C.q_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_small

/-- info: 'TDLean.PureReal.C.n1_mul_ofQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_mul_ofQ

/-- info: 'TDLean.PureReal.C.ducω' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ducω

/-- info: 'TDLean.PureReal.C.deriv_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.deriv_uc
