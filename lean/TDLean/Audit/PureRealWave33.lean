/-
  TDLean.Audit.PureRealWave33 -- axiom guards for: F6: zeta continued to Re s >= 0 by Euler-Maclaurin.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.EMZeta

/-! ### F6: zeta continued to Re s >= 0 by Euler-Maclaurin

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.telK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.telK

/-- info: 'TDLean.PureReal.R.tail_telK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.tail_telK

/-- info: 'TDLean.PureReal.R.tail_telK'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.tail_telK'

/-- info: 'TDLean.PureReal.R.tel_nearK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.tel_nearK

/-- info: 'TDLean.PureReal.R.telSeqK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.telSeqK

/-- info: 'TDLean.PureReal.R.abs_sub_le_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_sub_le_of

/-- info: 'TDLean.PureReal.CauchySeq.lim_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CauchySeq.lim_abs_le

/-- info: 'TDLean.PureReal.R.psum_tel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.psum_tel

/-- info: 'TDLean.PureReal.R.psum_tel'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.psum_tel'

/-- info: 'TDLean.PureReal.C.esum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.esum

/-- info: 'TDLean.PureReal.C.corrE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.corrE

/-- info: 'TDLean.PureReal.C.tailC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tailC

/-- info: 'TDLean.PureReal.C.Kd_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Kd_nonneg

/-- info: 'TDLean.PureReal.C.emtail_hu' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.emtail_hu

/-- info: 'TDLean.PureReal.C.zetaE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaE

/-- info: 'TDLean.PureReal.C.tailC_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tailC_bound
