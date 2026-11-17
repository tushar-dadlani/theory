/-
  TDLean.Audit.PureRealWave569 -- axiom guards for: PureReal H469 (PNbTailThm308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PNbTailThm308

/-! ### PureReal H469 (PNbTailThm308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.NB.trB_Pv'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.trB_Pv'

/-- info: 'TDLean.PureReal.NB.tail_thm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tail_thm

/-- info: 'TDLean.PureReal.NB.tsK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tsK

/-- info: 'TDLean.PureReal.NB.tailSum_tsK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tailSum_tsK

/-- info: 'TDLean.PureReal.NB.blt_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.blt_false

/-- info: 'TDLean.PureReal.NB.tsK_stable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tsK_stable

/-- info: 'TDLean.PureReal.NB.tsK_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tsK_shift

/-- info: 'TDLean.PureReal.NB.tsK_ts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tsK_ts

/-- info: 'TDLean.PureReal.NB.tailSum_ts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tailSum_ts

/-- info: 'TDLean.PureReal.NB.ts_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.ts_congr

/-- info: 'TDLean.PureReal.NB.tail_thm_trAL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tail_thm_trAL

/-- info: 'TDLean.PureReal.NB.tailId_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tailId_all

/-- info: 'TDLean.PureReal.NB.tailThm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tailThm

/-- info: 'TDLean.PureReal.NB.tailConj_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tailConj_false

/-- info: 'TDLean.PureReal.NB.tail_thm_trNb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.NB.tail_thm_trNb
