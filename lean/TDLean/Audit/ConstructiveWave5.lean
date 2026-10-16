/-
  TDLean.Audit.ConstructiveWave5 -- axiom guards for: Constructive ladder -- `exp (x + y) = exp x · exp y`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ExpAdd

/-! ### Constructive ladder -- `exp (x + y) = exp x · exp y`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.sumTo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sumTo

/-- info: 'TDLean.Constructive.tm_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tm_add

/-- info: 'TDLean.Constructive.fubini' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.fubini

/-- info: 'TDLean.Constructive.tay_add_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_add_tri

/-- info: 'TDLean.Constructive.tay_mul_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_mul_sub

/-- info: 'TDLean.Constructive.prod_term_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.prod_term_le

/-- info: 'TDLean.Constructive.pe_arith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.pe_arith

/-- info: 'TDLean.Constructive.tay_mul_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tay_mul_close

/-- info: 'TDLean.Constructive.R.exp_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_add
