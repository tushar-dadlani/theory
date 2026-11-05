/-
  TDLean.Audit.PureRealWave11 -- axiom guards for: C3, the derivative of a power series, cos' = -sin and sin' = cos.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.TrigDeriv

/-! ### C3, the derivative of a power series, cos' = -sin and sin' = cos

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.dtm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.dtm

/-- info: 'TDLean.PureReal.dtm_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.dtm_zero

/-- info: 'TDLean.PureReal.dtm_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.dtm_succ

/-- info: 'TDLean.PureReal.abs_sum_inv_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_sum_inv_le

/-- info: 'TDLean.PureReal.abs_dtm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.abs_dtm_le

/-- info: 'TDLean.PureReal.shiftC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.shiftC

/-- info: 'TDLean.PureReal.shiftC_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.shiftC_bd

/-- info: 'TDLean.PureReal.tys_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tys_deriv

/-- info: 'TDLean.PureReal.Zs_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Zs_eqv

/-- info: 'TDLean.PureReal.ser_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.ser_core

/-- info: 'TDLean.PureReal.dZs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.dZs

/-- info: 'TDLean.PureReal.R.ser_hasDerivR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ser_hasDerivR

/-- info: 'TDLean.PureReal.tys_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.tys_neg

/-- info: 'TDLean.PureReal.negC_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.negC_bd

/-- info: 'TDLean.PureReal.R.ser_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.ser_neg

/-- info: 'TDLean.PureReal.R.cos_hasDerivR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.cos_hasDerivR

/-- info: 'TDLean.PureReal.R.sin_hasDerivR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sin_hasDerivR
