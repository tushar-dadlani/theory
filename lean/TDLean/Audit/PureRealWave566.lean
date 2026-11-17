/-
  TDLean.Audit.PureRealWave566 -- axiom guards for: PureReal H466 (PNbTail308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PNbTail308

/-! ### PureReal H466 (PNbTail308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.NB.ts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.ts

/-- info: 'TDLean.PureReal.NB.PeelRec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.PeelRec

/-- info: 'TDLean.PureReal.NB.tail_aux' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tail_aux

/-- info: 'TDLean.PureReal.NB.tail_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tail_alg

/-- info: 'TDLean.PureReal.NB.closedC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.closedC

/-- info: 'TDLean.PureReal.NB.tail_of_peel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tail_of_peel

/-- info: 'TDLean.PureReal.NB.closedC_trAL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.closedC_trAL
