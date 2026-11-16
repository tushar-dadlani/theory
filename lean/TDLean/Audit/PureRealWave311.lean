/-
  TDLean.Audit.PureRealWave311 -- axiom guards for: PureReal H264 (CRSTail308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRSTail308

/-! ### PureReal H264 (CRSTail308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.crstai_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.crstai_re1

/-- info: 'TDLean.PureReal.C.crstai_re2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.crstai_re2

/-- info: 'TDLean.PureReal.C.Tint_crude' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Tint_crude

/-- info: 'TDLean.PureReal.C.lamRS_re_ge_rho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lamRS_re_ge_rho

/-- info: 'TDLean.PureReal.C.rsTailC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rsTailC

/-- info: 'TDLean.PureReal.C.crstai_re3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.crstai_re3

/-- info: 'TDLean.PureReal.C.rho_sq_grow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rho_sq_grow

/-- info: 'TDLean.PureReal.C.crstai_re4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.crstai_re4

/-- info: 'TDLean.PureReal.C.crstai_re5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.crstai_re5

/-- info: 'TDLean.PureReal.C.Tser_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Tser_tail
