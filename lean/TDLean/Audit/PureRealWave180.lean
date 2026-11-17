/-
  TDLean.Audit.PureRealWave180 -- axiom guards for: PureReal H140 (CXiLine).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CXiLine

/-! ### PureReal H140 (CXiLine)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.wZc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wZc

/-- info: 'TDLean.PureReal.C.rH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rH

/-- info: 'TDLean.PureReal.C.KF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.KF

/-- info: 'TDLean.PureReal.C.H1_K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.H1_K

/-- info: 'TDLean.PureReal.C.H1_I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.H1_I

/-- info: 'TDLean.PureReal.C.rH_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rH_le

/-- info: 'TDLean.PureReal.C.hole_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hole_inj

/-- info: 'TDLean.PureReal.C.hole_line' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hole_line

/-- info: 'TDLean.PureReal.C.hole_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hole_unique

/-- info: 'TDLean.PureReal.C.H1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.H1
