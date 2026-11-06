/-
  TDLean.Audit.PureRealWave35 -- axiom guards for: F8: complex box arithmetic.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.BoxArith

/-! ### F8: complex box arithmetic

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.aLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.aLo

/-- info: 'TDLean.PureReal.aHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.aHi

/-- info: 'TDLean.PureReal.R.cmul_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cmul_lo

/-- info: 'TDLean.PureReal.R.cmul_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cmul_hi

/-- info: 'TDLean.PureReal.mulLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.mulLo

/-- info: 'TDLean.PureReal.mulHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.mulHi

/-- info: 'TDLean.PureReal.xy_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.xy_split

/-- info: 'TDLean.PureReal.R.mul_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_lo

/-- info: 'TDLean.PureReal.R.mul_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_hi

/-- info: 'TDLean.PureReal.C.pbNeg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pbNeg

/-- info: 'TDLean.PureReal.C.pbConj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pbConj

/-- info: 'TDLean.PureReal.C.pbMul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pbMul

/-- info: 'TDLean.PureReal.C.pbQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pbQ

/-- info: 'TDLean.PureReal.C.R.neg_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.neg_lo

/-- info: 'TDLean.PureReal.C.R.neg_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.neg_hi

/-- info: 'TDLean.PureReal.C.inPB_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inPB_neg

/-- info: 'TDLean.PureReal.C.inPB_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inPB_conj

/-- info: 'TDLean.PureReal.C.inPB_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inPB_q

/-- info: 'TDLean.PureReal.C.lo_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lo_sub

/-- info: 'TDLean.PureReal.C.hi_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hi_sub

/-- info: 'TDLean.PureReal.C.inPB_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inPB_mul

/-- info: 'TDLean.PureReal.C.qmaxAbs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qmaxAbs

/-- info: 'TDLean.PureReal.C.abs_le_qmax' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_le_qmax

/-- info: 'TDLean.PureReal.C.pbN1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pbN1

/-- info: 'TDLean.PureReal.C.n1_of_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_of_box

/-- info: 'TDLean.PureReal.CE.getB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.getB

/-- info: 'TDLean.PureReal.CE.box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.box

/-- info: 'TDLean.PureReal.CE.box_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.box_sound

/-- info: 'TDLean.PureReal.CE.in1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.in1
