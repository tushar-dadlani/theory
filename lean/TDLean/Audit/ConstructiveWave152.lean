/-
  TDLean.Audit.ConstructiveWave152 -- axiom guards for: Constructive ladder --
  e^z = 1 forces z = 2πin.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindInt

/-- info: 'TDLean.Constructive.Q.rnd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.rnd

/-- info: 'TDLean.Constructive.Q.rnd_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.rnd_close

/-- info: 'TDLean.Constructive.Cx.R.eqv_zero_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.eqv_zero_of_sq

/-- info: 'TDLean.Constructive.Cx.R.le_zero_of_one_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.le_zero_of_one_add

/-- info: 'TDLean.Constructive.Cx.R.exp_eq_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.exp_eq_one

/-- info: 'TDLean.Constructive.Cx.R.eq_one_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.eq_one_of_sq

/-- info: 'TDLean.Constructive.Cx.exp_one_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_one_parts

/-- info: 'TDLean.Constructive.Cx.R.le_of_sin_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.le_of_sin_zero

/-- info: 'TDLean.Constructive.Cx.R.cos_one_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.cos_one_zero

/-- info: 'TDLean.Constructive.Cx.ee_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_int

/-- info: 'TDLean.Constructive.Cx.exp_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_one

/-- info: 'TDLean.Constructive.Cx.exp_one_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_one_int
