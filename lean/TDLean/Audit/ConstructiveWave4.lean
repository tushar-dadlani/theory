/-
  TDLean.Audit.ConstructiveWave4 -- axiom guards for: Constructive ladder -- `exp` as a function.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Exp

/-! ### Constructive ladder -- `exp` as a function

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.tm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tm

/-- info: 'TDLean.Constructive.abs_tm_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.abs_tm_le

/-- info: 'TDLean.Constructive.tay_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_tail

/-- info: 'TDLean.Constructive.tay_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_close

/-- info: 'TDLean.Constructive.tm_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tm_pow_le

/-- info: 'TDLean.Constructive.tm_deg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tm_deg_le

/-- info: 'TDLean.Constructive.abs_tm_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.abs_tm_sub

/-- info: 'TDLean.Constructive.tay_le_Cbd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_le_Cbd

/-- info: 'TDLean.Constructive.tay_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_lip

/-- info: 'TDLean.Constructive.R.exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp

/-- info: 'TDLean.Constructive.R.exp_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_respects

/-- info: 'TDLean.Constructive.R.exp_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_zero

/-- info: 'TDLean.Constructive.tm_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tm_small

/-- info: 'TDLean.Constructive.partialE_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.partialE_eqv

/-- info: 'TDLean.Constructive.R.exp_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_one
