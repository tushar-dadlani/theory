/-
  TDLean.Audit.ConstructiveWave882 -- axiom guards for: telescoping tail certificates for series of rationals (tele_up, tele_lo, TSer, TSer.le_up, TSer.le_lo); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTeleCert

/-! ### W882

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.tqsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tqsum

/-- info: 'TDLean.Constructive.le_of_sub_eq_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.le_of_sub_eq_nat

/-- info: 'TDLean.Constructive.tqsum_step_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tqsum_step_le

/-- info: 'TDLean.Constructive.tqsum_step_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tqsum_step_ge

/-- info: 'TDLean.Constructive.tele_up' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tele_up

/-- info: 'TDLean.Constructive.tele_lo' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tele_lo

/-- info: 'TDLean.Constructive.tqsum_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tqsum_mono

/-- info: 'TDLean.Constructive.wtw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.wtw

/-- info: 'TDLean.Constructive.wtw_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.wtw_nonneg

/-- info: 'TDLean.Constructive.TSer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.TSer

/-- info: 'TDLean.Constructive.TSer.close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.TSer.close

/-- info: 'TDLean.Constructive.TSer.reg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.TSer.reg_le

/-- info: 'TDLean.Constructive.TSer.toR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.TSer.toR

/-- info: 'TDLean.Constructive.TSer.le_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.TSer.le_up

/-- info: 'TDLean.Constructive.frac_le_inv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.frac_le_inv

/-- info: 'TDLean.Constructive.tail_arith' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tail_arith

/-- info: 'TDLean.Constructive.TSer.le_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.TSer.le_lo

/-- info: 'TDLean.Constructive.q3_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.q3_le

/-- info: 'TDLean.Constructive.q3_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.q3_ge

/-- info: 'TDLean.Constructive.tq_nonneg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tq_nonneg_of

/-- info: 'TDLean.Constructive.q_le_frac' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.q_le_frac
