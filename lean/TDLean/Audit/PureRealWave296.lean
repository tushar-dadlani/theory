/-
  TDLean.Audit.PureRealWave296 -- axiom guards for: Descartes' rule of signs for rational polynomials (V p = V q + m + 2k for p = (X - r1)...(X - rm) q, all ri > 0), with no axioms.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Descartes

/-! ### Descartes' rule of signs for rational polynomials (V p = V q + m + 2k for p = (X - r1)...(X - rm) q, all ri > 0), with no axioms

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.num_pos_of_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.num_pos_of_pos

/-- info: 'TDLean.PureReal.Q.pos_of_num_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.pos_of_num_pos

/-- info: 'TDLean.PureReal.Q.mul_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mul_pos

/-- info: 'TDLean.PureReal.Q.lt_of_lt_of_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_of_lt_of_eqv

/-- info: 'TDLean.PureReal.Q.lt_of_eqv_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_of_eqv_of_lt

/-- info: 'TDLean.PureReal.Q.neg_pos_of_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_pos_of_lt

/-- info: 'TDLean.PureReal.Q.lt_of_neg_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.lt_of_neg_pos

/-- info: 'TDLean.PureReal.Q.sgn_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sgn_pos

/-- info: 'TDLean.PureReal.Q.pos_of_sgn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.pos_of_sgn

/-- info: 'TDLean.PureReal.Q.sgn_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sgn_neg

/-- info: 'TDLean.PureReal.Q.neg_of_sgn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.neg_of_sgn

/-- info: 'TDLean.PureReal.Q.sgn_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sgn_zero

/-- info: 'TDLean.PureReal.Q.pos_combo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.pos_combo

/-- info: 'TDLean.PureReal.Q.pos_combo'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.pos_combo'

/-- info: 'TDLean.PureReal.Q.sgn_sbtw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sgn_sbtw

/-- info: 'TDLean.PureReal.Q.mulLin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mulLin

/-- info: 'TDLean.PureReal.Q.mulLins' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.mulLins

/-- info: 'TDLean.PureReal.Q.AllPos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.AllPos

/-- info: 'TDLean.PureReal.Q.cl_mulLin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.cl_mulLin

/-- info: 'TDLean.PureReal.Q.descartes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.descartes

/-- info: 'TDLean.PureReal.Q.nz_mulLin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.nz_mulLin

/-- info: 'TDLean.PureReal.Q.descartes_roots' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.descartes_roots

/-- info: 'TDLean.PureReal.Q.roots_le_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.roots_le_V

/-- info: 'TDLean.PureReal.Q.cubic_example' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.cubic_example
