/-
  TDLean.Audit.PureRealWave213 -- axiom guards for: PureReal H173 (CRootBd308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRootBd308

/-! ### PureReal H173 (CRootBd308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.rbC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rbC

/-- info: 'TDLean.PureReal.C.rbT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rbT

/-- info: 'TDLean.PureReal.C.rbC_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rbC_nonneg

/-- info: 'TDLean.PureReal.C.one_le_succ_nn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_le_succ_nn

/-- info: 'TDLean.PureReal.C.rb_term' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rb_term

/-- info: 'TDLean.PureReal.C.rb_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rb_sq

/-- info: 'TDLean.PureReal.C.rb_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rb_re1

/-- info: 'TDLean.PureReal.C.rb_B' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rb_B

/-- info: 'TDLean.PureReal.C.rb_big' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rb_big

/-- info: 'TDLean.PureReal.C.root_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.root_bound
