/-
  TDLean.Audit.PureRealWave280 -- axiom guards for: PureReal H240 (CSideQuad308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideQuad308

/-! ### PureReal H240 (CSideQuad308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.sq_alg1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sq_alg1

/-- info: 'TDLean.PureReal.C.sq_alg2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sq_alg2

/-- info: 'TDLean.PureReal.C.sq_alg3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sq_alg3

/-- info: 'TDLean.PureReal.C.R.sq_le_of_between' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.sq_le_of_between

/-- info: 'TDLean.PureReal.C.normSq_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_box

/-- info: 'TDLean.PureReal.C.pcChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pcChk

/-- info: 'TDLean.PureReal.C.piece_logbox' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.piece_logbox
