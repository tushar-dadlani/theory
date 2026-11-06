/-
  TDLean.Audit.PureRealWave57 -- axiom guards for: H19: CFourier.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CFourier

/-! ### H19: CFourier

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.cadd_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cadd_algL

/-- info: 'TDLean.PureReal.C.cadd_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cadd_algR

/-- info: 'TDLean.PureReal.C.cadd_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cadd_alg

/-- info: 'TDLean.PureReal.C.eeS_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eeS_algL

/-- info: 'TDLean.PureReal.C.eeS_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eeS_algR

/-- info: 'TDLean.PureReal.C.eeS_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eeS_alg

/-- info: 'TDLean.PureReal.C.ofR_mul'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR_mul'

/-- info: 'TDLean.PureReal.C.ee_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ee_add

/-- info: 'TDLean.PureReal.C.ee_nat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ee_nat

/-- info: 'TDLean.PureReal.C.ee_negnat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ee_negnat

/-- info: 'TDLean.PureReal.C.eeSω' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eeSω

/-- info: 'TDLean.PureReal.C.abs_mul_le_qn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_mul_le_qn

/-- info: 'TDLean.PureReal.C.eeS_hasDerivR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eeS_hasDerivR

/-- info: 'TDLean.PureReal.C.one_le_twoPi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_le_twoPi

/-- info: 'TDLean.PureReal.C.one_le_n1_c2pi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_le_n1_c2pi

/-- info: 'TDLean.PureReal.C.int_eeS_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int_eeS_zero
