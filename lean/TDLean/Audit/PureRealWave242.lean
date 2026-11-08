/-
  TDLean.Audit.PureRealWave242 -- axiom guards for: PureReal H202 (CMomentZero308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMomentZero308

/-! ### PureReal H202 (CMomentZero308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.subc0_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subc0_algL

/-- info: 'TDLean.PureReal.C.subc0_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subc0_alg

/-- info: 'TDLean.PureReal.C.subc0_hasDerivOnD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subc0_hasDerivOnD

/-- info: 'TDLean.PureReal.C.iG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.iG

/-- info: 'TDLean.PureReal.C.mK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mK

/-- info: 'TDLean.PureReal.C.in_rB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.in_rB

/-- info: 'TDLean.PureReal.C.mom_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mom_hasDeriv

/-- info: 'TDLean.PureReal.C.wF1_eq_mom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wF1_eq_mom

/-- info: 'TDLean.PureReal.C.wind1_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wind1_zero
