/-
  TDLean.Audit.FactorWave5 -- axiom guards for: Factor wave 5: e from a normalised multiplicative flow.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.Flow

/-! ### Factor wave 5: e from a normalised multiplicative flow

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.MulFlow.zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.zero

/-- info: 'TDLean.Factor.MulFlow.near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.near

/-- info: 'TDLean.Factor.MulFlow.F_nsm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.F_nsm

/-- info: 'TDLean.Factor.MulFlow.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.bound

/-- info: 'TDLean.Factor.MulFlow.deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.deriv

/-- info: 'TDLean.Factor.MulFlow.P_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.P_deriv

/-- info: 'TDLean.Factor.MulFlow.P_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.P_const

/-- info: 'TDLean.Factor.MulFlow.eq_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.eq_exp

/-- info: 'TDLean.Factor.MulFlow.e_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.e_eq

/-- info: 'TDLean.Factor.MulFlow.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.MulFlow.unique

/-- info: 'TDLean.Factor.expFlow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.expFlow

