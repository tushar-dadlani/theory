/-
  TDLean.Audit.PureRealWave240 -- axiom guards for: PureReal H200 (CMomPrep308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMomPrep308

/-! ### PureReal H200 (CMomPrep308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.psumN_norm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumN_norm_le

/-- info: 'TDLean.PureReal.C.dsq0_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsq0_alg

/-- info: 'TDLean.PureReal.C.dsq_of_far' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsq_of_far

/-- info: 'TDLean.PureReal.C.hmG_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hmG_q

/-- info: 'TDLean.PureReal.C.qmr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qmr

/-- info: 'TDLean.PureReal.C.hmG_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hmG_mono
