/-
  TDLean.Audit.PureRealWave292 -- axiom guards for: L3: the natural scale of the logarithm fixed by counting (normalisation theorem).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.LogNatural

/-! ### L3: the natural scale of the logarithm fixed by counting (normalisation theorem)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Chi.ell_step_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_step_le

/-- info: 'TDLean.PureReal.Chi.ell_gap_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_gap_of

/-- info: 'TDLean.PureReal.Chi.ell_step_upper' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_step_upper

/-- info: 'TDLean.PureReal.Chi.ell_step_lower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Chi.ell_step_lower

/-- info: 'TDLean.PureReal.LogLike.StepUpper' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.StepUpper

/-- info: 'TDLean.PureReal.LogLike.StepLower' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.StepLower

/-- info: 'TDLean.PureReal.LogLike.cancel_add_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.cancel_add_left

/-- info: 'TDLean.PureReal.LogLike.step_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.step_scale

/-- info: 'TDLean.PureReal.LogLike.two_le_of_steps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.two_le_of_steps

/-- info: 'TDLean.PureReal.LogLike.two_le_ell_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.two_le_ell_two

/-- info: 'TDLean.PureReal.LogLike.ell_two_le_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.ell_two_le_two

/-- info: 'TDLean.PureReal.LogLike.eqv_of_holder' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.eqv_of_holder

/-- info: 'TDLean.PureReal.LogLike.eq_ell_of_steps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.LogLike.eq_ell_of_steps
