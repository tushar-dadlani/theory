/-
  TDLean.Audit.PureRealWave243 -- axiom guards for: PureReal H203 (CMomentExact308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMomentExact308

/-! ### PureReal H203 (CMomentExact308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.c2pi_succL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.c2pi_succL

/-- info: 'TDLean.PureReal.C.c2pi_succR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.c2pi_succR

/-- info: 'TDLean.PureReal.C.c2pi_succ_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.c2pi_succ_alg

/-- info: 'TDLean.PureReal.C.wind1_iter2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wind1_iter2

/-- info: 'TDLean.PureReal.C.wind1_mod' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wind1_mod
