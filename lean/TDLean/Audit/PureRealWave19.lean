/-
  TDLean.Audit.PureRealWave19 -- axiom guards for: D2a, parity, the product formula, the alternating bound and the slope of cos.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.TrigPar

/-! ### D2a, parity, the product formula, the alternating bound and the slope of cos

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.ParT.negx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.negx

/-- info: 'TDLean.PureReal.ParT.bndN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.bndN

/-- info: 'TDLean.PureReal.ParT.dcn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.dcn

/-- info: 'TDLean.PureReal.ParT.dsn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.dsn

/-- info: 'TDLean.PureReal.ParT.P' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.P

/-- info: 'TDLean.PureReal.ParT.Qf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.Qf

/-- info: 'TDLean.PureReal.ParT.P_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.P_respects

/-- info: 'TDLean.PureReal.ParT.Q_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.Q_respects

/-- info: 'TDLean.PureReal.ParT.le2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.le2

/-- info: 'TDLean.PureReal.ParT.P_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.P_deriv

/-- info: 'TDLean.PureReal.ParT.Q_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.Q_deriv

/-- info: 'TDLean.PureReal.ParT.neg_zero_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.neg_zero_eqv

/-- info: 'TDLean.PureReal.ParT.P_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.P_zero

/-- info: 'TDLean.PureReal.ParT.Q_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.Q_zero

/-- info: 'TDLean.PureReal.ParT.P_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.P_const

/-- info: 'TDLean.PureReal.ParT.Q_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.Q_const

/-- info: 'TDLean.PureReal.R.cos_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_neg

/-- info: 'TDLean.PureReal.R.sin_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_neg

/-- info: 'TDLean.PureReal.R.cos_sub_cos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_sub_cos

/-- info: 'TDLean.PureReal.ParT.cs_four' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.cs_four

/-- info: 'TDLean.PureReal.ParT.sinC_period' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.sinC_period

/-- info: 'TDLean.PureReal.ParT.tm_step2_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.tm_step2_le

/-- info: 'TDLean.PureReal.ParT.tys_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.tys_succ

/-- info: 'TDLean.PureReal.ParT.S_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.S_zero

/-- info: 'TDLean.PureReal.ParT.S_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.S_one

/-- info: 'TDLean.PureReal.ParT.S_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.S_neg

/-- info: 'TDLean.PureReal.ParT.sc0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.sc0

/-- info: 'TDLean.PureReal.ParT.sc1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.sc1

/-- info: 'TDLean.PureReal.ParT.sc2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.sc2

/-- info: 'TDLean.PureReal.ParT.sc3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.sc3

/-- info: 'TDLean.PureReal.ParT.D_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.D_all

/-- info: 'TDLean.PureReal.ParT.decomp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.decomp

/-- info: 'TDLean.PureReal.ParT.S_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ParT.S_ge

/-- info: 'TDLean.PureReal.R.sin_ge_cubic' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_ge_cubic

/-- info: 'TDLean.PureReal.tm3_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tm3_eqv

/-- info: 'TDLean.PureReal.cubic_third' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.cubic_third

/-- info: 'TDLean.PureReal.cubic_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.cubic_half

/-- info: 'TDLean.PureReal.R.sin_ge_third' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_ge_third

/-- info: 'TDLean.PureReal.R.sin_ge_half' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_ge_half

/-- info: 'TDLean.PureReal.R.cos_slope' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_slope
