/-
  TDLean.Audit.PureRealWave60 -- axiom guards for: H22: CTaylorRep.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTaylorRep

/-! ### H22: CTaylorRep

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.splitc_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.splitc_algL

/-- info: 'TDLean.PureReal.C.splitc_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.splitc_algR

/-- info: 'TDLean.PureReal.C.splitc_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.splitc_alg

/-- info: 'TDLean.PureReal.C.csub_alg'L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.csub_alg'L

/-- info: 'TDLean.PureReal.C.csub_alg'R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.csub_alg'R

/-- info: 'TDLean.PureReal.C.csub_alg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.csub_alg'

/-- info: 'TDLean.PureReal.C.n1_c2pi_mul_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_c2pi_mul_eqv

/-- info: 'TDLean.PureReal.C.norm_le_c2pi_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_le_c2pi_mul

/-- info: 'TDLean.PureReal.C.one_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_uc

/-- info: 'TDLean.PureReal.C.one_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_bd

/-- info: 'TDLean.PureReal.C.tcoef_one_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tcoef_one_zero

/-- info: 'TDLean.PureReal.C.tcoef_one_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tcoef_one_succ

/-- info: 'TDLean.PureReal.C.esum_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum_one

/-- info: 'TDLean.PureReal.C.Cone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Cone

/-- info: 'TDLean.PureReal.C.cR_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cR_small

/-- info: 'TDLean.PureReal.C.circ_inv_2pii' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.circ_inv_2pii

/-- info: 'TDLean.PureReal.C.civ_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.civ_norm

/-- info: 'TDLean.PureReal.C.civ_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.civ_inv

/-- info: 'TDLean.PureReal.C.civ_uc_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.civ_uc_bd

/-- info: 'TDLean.PureReal.C.uc_one_civ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uc_one_civ

/-- info: 'TDLean.PureReal.C.one_civ_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_civ_bd

/-- info: 'TDLean.PureReal.C.uc_A1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uc_A1

/-- info: 'TDLean.PureReal.C.uc_Gt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uc_Gt

/-- info: 'TDLean.PureReal.C.cauchy_formula' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cauchy_formula

/-- info: 'TDLean.PureReal.C.taylor_rep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.taylor_rep
