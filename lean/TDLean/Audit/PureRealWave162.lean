/-
  TDLean.Audit.PureRealWave162 -- axiom guards for: PureReal H122 (CThetaRun).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CThetaRun

/-! ### PureReal H122 (CThetaRun)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.bC0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bC0

/-- info: 'TDLean.PureReal.C.bC1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bC1

/-- info: 'TDLean.PureReal.C.bC2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bC2

/-- info: 'TDLean.PureReal.C.bC3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bC3

/-- info: 'TDLean.PureReal.C.runP_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.runP_nil

/-- info: 'TDLean.PureReal.C.runP_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.runP_cons

/-- info: 'TDLean.PureReal.C.runP_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.runP_append

/-- info: 'TDLean.PureReal.C.runP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.runP
