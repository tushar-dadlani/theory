/-
  TDLean.Audit.PureRealWave543 -- axiom guards for: PureReal H443 (PRamGrowth).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamGrowth

/-! ### PureReal H443 (PRamGrowth)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.inner_vadd_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_vadd_l

/-- info: 'TDLean.PureReal.Ram.inner_vadd_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.inner_vadd_r

/-- info: 'TDLean.PureReal.Ram.vscale_vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vscale_vadd

/-- info: 'TDLean.PureReal.Ram.vscale_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vscale_comm

/-- info: 'TDLean.PureReal.Ram.vadd4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vadd4

/-- info: 'TDLean.PureReal.Ram.uP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.uP

/-- info: 'TDLean.PureReal.Ram.uP_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.uP_len

/-- info: 'TDLean.PureReal.Ram.uP_veqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.uP_veqv

/-- info: 'TDLean.PureReal.Ram.uP_vadd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.uP_vadd

/-- info: 'TDLean.PureReal.Ram.uP_vscale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.uP_vscale

/-- info: 'TDLean.PureReal.Ram.vscale_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.vscale_one

/-- info: 'TDLean.PureReal.Ram.uP_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.uP_sum

/-- info: 'TDLean.PureReal.Ram.En' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.En

/-- info: 'TDLean.PureReal.Ram.energy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.energy

/-- info: 'TDLean.PureReal.Ram.growth_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.growth_alg

/-- info: 'TDLean.PureReal.Ram.zq_four' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_four

/-- info: 'TDLean.PureReal.Ram.u_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.u_bound
