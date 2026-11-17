/-
  TDLean.Audit.PureRealWave544 -- axiom guards for: PureReal H444 (PRamNbTrace).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamNbTrace

/-! ### PureReal H444 (PRamNbTrace)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.sP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sP

/-- info: 'TDLean.PureReal.Ram.geo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.geo

/-- info: 'TDLean.PureReal.Ram.sP_geo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sP_geo

/-- info: 'TDLean.PureReal.Ram.vscale_ones_lin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vscale_ones_lin

/-- info: 'TDLean.PureReal.Ram.uP_ones' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.uP_ones

/-- info: 'TDLean.PureReal.Ram.q_sub_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_sub_nonneg

/-- info: 'TDLean.PureReal.Ram.cs_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.cs_bound

/-- info: 'TDLean.PureReal.Ram.qp_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qp_add

/-- info: 'TDLean.PureReal.Ram.qp_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qp_mono

/-- info: 'TDLean.PureReal.Ram.zq_nat_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_nat_le

/-- info: 'TDLean.PureReal.Ram.nbV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nbV

/-- info: 'TDLean.PureReal.Ram.trNbV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.trNbV

/-- info: 'TDLean.PureReal.Ram.nbV_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nbV_veqv

/-- info: 'TDLean.PureReal.Ram.nbV_vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nbV_vscale

/-- info: 'TDLean.PureReal.Ram.nbV_vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nbV_vadd

/-- info: 'TDLean.PureReal.Ram.bnd4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.bnd4

/-- info: 'TDLean.PureReal.Ram.nb_unit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nb_unit

/-- info: 'TDLean.PureReal.Ram.sum_step2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sum_step2

/-- info: 'TDLean.PureReal.Ram.nb_trace' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.nb_trace
