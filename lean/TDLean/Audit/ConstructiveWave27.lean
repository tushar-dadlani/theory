/-
  TDLean.Audit.ConstructiveWave27 -- axiom guards for: Constructive ladder -- complex numbers.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Complex

/-! ### Constructive ladder -- complex numbers as pairs; `cis`, Euler, `exp`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mul_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_respects

/-- info: 'TDLean.Constructive.Cx.mul_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_assoc

/-- info: 'TDLean.Constructive.Cx.mul_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_add

/-- info: 'TDLean.Constructive.Cx.I_mul_I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.I_mul_I

/-- info: 'TDLean.Constructive.Cx.normSq_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_mul

/-- info: 'TDLean.Constructive.Cx.mul_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul_conj

/-- info: 'TDLean.Constructive.Cx.cis_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cis_add

/-- info: 'TDLean.Constructive.Cx.normSq_cis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_cis

/-- info: 'TDLean.Constructive.Cx.cis_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cis_neg

/-- info: 'TDLean.Constructive.Cx.cis_periodic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cis_periodic

/-- info: 'TDLean.Constructive.Cx.cis_pi_add_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cis_pi_add_one

/-- info: 'TDLean.Constructive.Cx.exp_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_add

/-- info: 'TDLean.Constructive.Cx.exp_I_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_I_mul

/-- info: 'TDLean.Constructive.Cx.exp_I_pi_add_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_I_pi_add_one

/-- info: 'TDLean.Constructive.Cx.exp_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ofR
