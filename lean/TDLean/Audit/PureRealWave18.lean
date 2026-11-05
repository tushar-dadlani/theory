/-
  TDLean.Audit.PureRealWave18 -- axiom guards for: D1, rational enclosures of exp, cos, sin and exp monotone on the reals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Enclose

/-! ### D1, rational enclosures of exp, cos, sin and exp monotone on the reals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.le_deg_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_deg_self

/-- info: 'TDLean.PureReal.R.ser_encl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ser_encl

/-- info: 'TDLean.PureReal.R.exp_encl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_encl

/-- info: 'TDLean.PureReal.R.cos_encl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_encl

/-- info: 'TDLean.PureReal.R.sin_encl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_encl

/-- info: 'TDLean.PureReal.R.le_of_encl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_encl

/-- info: 'TDLean.PureReal.R.ge_of_encl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ge_of_encl

/-- info: 'TDLean.PureReal.R.near_seq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.near_seq

/-- info: 'TDLean.PureReal.R.exp_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_nonneg

/-- info: 'TDLean.PureReal.R.near_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.near_shift

/-- info: 'TDLean.PureReal.R.shift_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.shift_bound

/-- info: 'TDLean.PureReal.R.exp_ge_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_ge_one

/-- info: 'TDLean.PureReal.R.exp_le_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_le_exp

/-- info: 'TDLean.PureReal.R.exp_gap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_gap

/-- info: 'TDLean.PureReal.R.exp_lt_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_lt_real
