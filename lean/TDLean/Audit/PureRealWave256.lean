/-
  TDLean.Audit.PureRealWave256 -- axiom guards for: PureReal H216 (CEMBd308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CEMBd308

/-! ### PureReal H216 (CEMBd308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.bd_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bd_re1

/-- info: 'TDLean.PureReal.C.npow_poly4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npow_poly4

/-- info: 'TDLean.PureReal.C.npow_poly4'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.npow_poly4'

/-- info: 'TDLean.PureReal.C.zEB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zEB

/-- info: 'TDLean.PureReal.C.bd_re2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bd_re2

/-- info: 'TDLean.PureReal.C.bd_re3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bd_re3

/-- info: 'TDLean.PureReal.C.bd_re4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bd_re4

/-- info: 'TDLean.PureReal.C.bd_re5' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bd_re5

/-- info: 'TDLean.PureReal.C.zetaE_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE_bd
