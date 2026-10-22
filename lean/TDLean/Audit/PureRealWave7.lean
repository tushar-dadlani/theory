/-
  TDLean.Audit.PureRealWave7 -- axiom guards for: axiom-free reals, R7: e from a normalised
  multiplicative flow (every normalised flow is exp, exp is one, F(1) = e)
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureFlow

/-! ### R7: flows

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.fmq_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.fmq_le

/-- info: 'TDLean.Factor.Pure.MulFlow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow

/-- info: 'TDLean.Factor.Pure.MulFlow.zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.zero

/-- info: 'TDLean.Factor.Pure.MulFlow.near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.near

/-- info: 'TDLean.Factor.Pure.MulFlow.nsm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.nsm

/-- info: 'TDLean.Factor.Pure.MulFlow.F_nsm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.F_nsm

/-- info: 'TDLean.Factor.Pure.MulFlow.nsm_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.nsm_eqv

/-- info: 'TDLean.Factor.Pure.MulFlow.pw_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.pw_bound

/-- info: 'TDLean.Factor.Pure.MulFlow.pieces' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.pieces

/-- info: 'TDLean.Factor.Pure.MulFlow.fB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.fB

/-- info: 'TDLean.Factor.Pure.MulFlow.bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.bound

/-- info: 'TDLean.Factor.Pure.MulFlow.deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.deriv

/-- info: 'TDLean.Factor.Pure.MulFlow.P' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.P

/-- info: 'TDLean.Factor.Pure.MulFlow.P_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.P_resp

/-- info: 'TDLean.Factor.Pure.MulFlow.P_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.P_deriv

/-- info: 'TDLean.Factor.Pure.MulFlow.P_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.P_const

/-- info: 'TDLean.Factor.Pure.MulFlow.eq_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.eq_exp

/-- info: 'TDLean.Factor.Pure.MulFlow.e_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.e_eq

/-- info: 'TDLean.Factor.Pure.MulFlow.unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.MulFlow.unique

/-- info: 'TDLean.Factor.Pure.expFlow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.expFlow
