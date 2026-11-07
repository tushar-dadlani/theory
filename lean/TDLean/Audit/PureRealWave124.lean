/-
  TDLean.Audit.PureRealWave124 -- axiom guards for: H84: CGauss2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGauss2

/-! ### H84: CGauss2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.HInt_dom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HInt_dom

/-- info: 'TDLean.PureReal.C.ga_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_shift

/-- info: 'TDLean.PureReal.C.gaU' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaU

/-- info: 'TDLean.PureReal.C.gaT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaT

/-- info: 'TDLean.PureReal.C.gaB3L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaB3L

/-- info: 'TDLean.PureReal.C.gaB3R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gaB3R

/-- info: 'TDLean.PureReal.C.ga_b3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_b3

/-- info: 'TDLean.PureReal.C.ga_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_bound

/-- info: 'TDLean.PureReal.C.ga_dom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ga_dom

/-- info: 'TDLean.PureReal.C.gauss_rate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gauss_rate
