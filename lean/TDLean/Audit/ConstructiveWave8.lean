/-
  TDLean.Audit.ConstructiveWave8 -- axiom guards for: Constructive ladder -- `log` as the inverse of `exp`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Log

/-! ### Constructive ladder -- `log` on `x > 0`, by bisection

`exp ∘ log = id`, `log ∘ exp = id`, `log (x y) = log x + log y`.

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.bis_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.bis_inv

/-- info: 'TDLean.Constructive.bis_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.bis_spec

/-- info: 'TDLean.Constructive.grid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.grid

/-- info: 'TDLean.Constructive.abs_grid_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.abs_grid_le

/-- info: 'TDLean.Constructive.top_not_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.top_not_le

/-- info: 'TDLean.Constructive.bottom_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.bottom_le

/-- info: 'TDLean.Constructive.lg_level' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lg_level

/-- info: 'TDLean.Constructive.lgK_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lgK_tail

/-- info: 'TDLean.Constructive.lin_contra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lin_contra

/-- info: 'TDLean.Constructive.lg_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lg_side

/-- info: 'TDLean.Constructive.R.logSeq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.logSeq

/-- info: 'TDLean.Constructive.R.log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log

/-- info: 'TDLean.Constructive.R.exp_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_log

/-- info: 'TDLean.Constructive.R.le_of_not_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_not_lt

/-- info: 'TDLean.Constructive.R.eqv_of_exp_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_of_exp_eqv

/-- info: 'TDLean.Constructive.R.log_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_exp

/-- info: 'TDLean.Constructive.R.log_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_respects

/-- info: 'TDLean.Constructive.invSucc_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.invSucc_mul_eqv

/-- info: 'TDLean.Constructive.R.PosBound.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.PosBound.mul

/-- info: 'TDLean.Constructive.R.log_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_mul

/-- info: 'TDLean.Constructive.R.log_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_one

/-- info: 'TDLean.Constructive.quad_le_tay' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.quad_le_tay

/-- info: 'TDLean.Constructive.top_not_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.top_not_le2

/-- info: 'TDLean.Constructive.upper_of_mul2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.upper_of_mul2

/-- info: 'TDLean.Constructive.bottom_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.bottom_le2

/-- info: 'TDLean.Constructive.lgA_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lgA_top

/-- info: 'TDLean.Constructive.lgA_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lgA_bot

/-- info: 'TDLean.Constructive.lgA_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lgA_mono

/-- info: 'TDLean.Constructive.tay_core2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_core2
