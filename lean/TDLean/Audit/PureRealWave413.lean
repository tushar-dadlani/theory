/-
  TDLean.Audit.PureRealWave413 -- axiom guards for: PureReal H313 (CXiSplit308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CXiSplit308

/-! ### PureReal H313 (CXiSplit308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.R.logC_mul_low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.logC_mul_low

/-- info: 'TDLean.PureReal.C.Zw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Zw

/-- info: 'TDLean.PureReal.C.xi_split_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_split_pt

/-- info: 'TDLean.PureReal.C.xi_normSq_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_normSq_split

/-- info: 'TDLean.PureReal.C.xi_logsplit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_logsplit

/-- info: 'TDLean.PureReal.C.half_add_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.half_add_alg

/-- info: 'TDLean.PureReal.C.sideUs_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideUs_split
