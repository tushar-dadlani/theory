/-
  TDLean.Audit.PureRealWave415 -- axiom guards for: PureReal H315 (CTuringAlg308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringAlg308

/-! ### PureReal H315 (CTuringAlg308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.tm_step1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_step1

/-- info: 'TDLean.PureReal.C.tm_step2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_step2

/-- info: 'TDLean.PureReal.C.tm_step3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_step3

/-- info: 'TDLean.PureReal.C.tm_step4a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_step4a

/-- info: 'TDLean.PureReal.C.tm_step4b' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_step4b

/-- info: 'TDLean.PureReal.C.turing_moment_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_moment_alg

/-- info: 'TDLean.PureReal.C.tm_rest_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_rest_alg

/-- info: 'TDLean.PureReal.C.turing_moment_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_moment_bd
