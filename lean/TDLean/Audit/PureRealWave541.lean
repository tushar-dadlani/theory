/-
  TDLean.Audit.PureRealWave541 -- axiom guards for: PureReal H441 (PRamSpec).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamSpec

/-! ### PureReal H441 (PRamSpec)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.bernoulli' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.bernoulli

/-- info: 'TDLean.PureReal.Ram.zq_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_inv

/-- info: 'TDLean.PureReal.Ram.qp_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qp_pos

/-- info: 'TDLean.PureReal.Ram.zq_mul_nat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_mul_nat

/-- info: 'TDLean.PureReal.Ram.q_neg_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.q_neg_le

/-- info: 'TDLean.PureReal.Ram.grow_contra' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.grow_contra

/-- info: 'TDLean.PureReal.Ram.rp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.rp

/-- info: 'TDLean.PureReal.Ram.sumR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sumR

/-- info: 'TDLean.PureReal.Ram.rp_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.rp_nonneg

/-- info: 'TDLean.PureReal.Ram.rp_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.rp_ge

/-- info: 'TDLean.PureReal.Ram.sumR_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sumR_nonneg

/-- info: 'TDLean.PureReal.Ram.le_sumR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.le_sumR

/-- info: 'TDLean.PureReal.Ram.spectrum_ram' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.spectrum_ram
