/-
  TDLean.Audit.PureRealWave10 -- axiom guards for: C2, cos and sin with no axioms at all (signed Taylor sums, the series on the reals, the coefficients i^k).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Trig

/-! ### C2, cos and sin with no axioms at all (signed Taylor sums, the series on the reals, the coefficients i^k)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.tys' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tys

/-- info: 'TDLean.PureReal.CB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CB

/-- info: 'TDLean.PureReal.abs_ctm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_ctm_le

/-- info: 'TDLean.PureReal.abs_tys_sub_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tys_sub_le

/-- info: 'TDLean.PureReal.tys_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tys_close

/-- info: 'TDLean.PureReal.abs_ctm_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_ctm_sub

/-- info: 'TDLean.PureReal.abs_tys_sub_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tys_sub_lip

/-- info: 'TDLean.PureReal.tys_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tys_lip

/-- info: 'TDLean.PureReal.abs_tys_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tys_le

/-- info: 'TDLean.PureReal.abs_tys_le_Cbd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_tys_le_Cbd

/-- info: 'TDLean.PureReal.R.ser' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ser

/-- info: 'TDLean.PureReal.R.ser_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ser_respects

/-- info: 'TDLean.PureReal.tys_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tys_zero

/-- info: 'TDLean.PureReal.R.ser_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ser_zero

/-- info: 'TDLean.PureReal.R.ser_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ser_bounded

/-- info: 'TDLean.PureReal.cs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.cs

/-- info: 'TDLean.PureReal.cosC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.cosC

/-- info: 'TDLean.PureReal.sinC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sinC

/-- info: 'TDLean.PureReal.cs_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.cs_bound

/-- info: 'TDLean.PureReal.cosC_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.cosC_bd

/-- info: 'TDLean.PureReal.sinC_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sinC_bd

/-- info: 'TDLean.PureReal.cosC_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.cosC_succ

/-- info: 'TDLean.PureReal.sinC_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.sinC_succ

/-- info: 'TDLean.PureReal.R.cos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos

/-- info: 'TDLean.PureReal.R.sin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin

/-- info: 'TDLean.PureReal.R.cos_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_respects

/-- info: 'TDLean.PureReal.R.sin_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_respects

/-- info: 'TDLean.PureReal.R.cos_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_zero

/-- info: 'TDLean.PureReal.R.sin_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_zero

/-- info: 'TDLean.PureReal.R.cos_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_bounded

/-- info: 'TDLean.PureReal.R.sin_bounded' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_bounded
