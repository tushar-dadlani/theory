/-
  TDLean.Audit.PureRealWave314 -- axiom guards for: PureReal H267 (CRSAngle308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRSAngle308

/-! ### PureReal H267 (CRSAngle308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.crsang_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.crsang_re1

/-- info: 'TDLean.PureReal.R.sin_nonneg_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_nonneg_two

/-- info: 'TDLean.PureReal.R.neg_neg_eqvA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.neg_neg_eqvA

/-- info: 'TDLean.PureReal.R.cos_anti_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_anti_two

/-- info: 'TDLean.PureReal.C.cos_ge_of_abs_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cos_ge_of_abs_le

/-- info: 'TDLean.PureReal.C.cosLow_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cosLow_of

/-- info: 'TDLean.PureReal.C.boxLow_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.boxLow_of
