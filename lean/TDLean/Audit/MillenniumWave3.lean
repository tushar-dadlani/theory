/-
  TDLean.Audit.MillenniumWave3 -- axiom guards for BSD-1b: absolute convergence of
  `Millennium.BSD.L` on `Re s > 3/2` (`TDLean/Millennium/BSDConv.lean`).
-/
import TDLean.Millennium.BSDConv

/-- info: 'TDLean.Millennium.BSD.ap_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap_abs_le

/-- info: 'TDLean.Millennium.BSD.apk_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.apk_inv

/-- info: 'TDLean.Millennium.BSD.apk_good_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.apk_good_le

/-- info: 'TDLean.Millennium.BSD.apk_bad_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.apk_bad_le

/-- info: 'TDLean.Millennium.BSD.an_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.an_mul

/-- info: 'TDLean.Millennium.BSD.an_prime_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.an_prime_pow

/-- info: 'TDLean.Millennium.BSD.absTerm_prime_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.absTerm_prime_pow_le

/-- info: 'TDLean.Millennium.BSD.local_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.local_le

/-- info: 'TDLean.Millennium.BSD.summable_absTerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.summable_absTerm

/-- info: 'TDLean.Millennium.BSD.L_summable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.L_summable

/-- info: 'TDLean.Millennium.BSD.L_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.L_hasSum

/-- info: 'TDLean.Millennium.BSD.IsModelOf.disc_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.IsModelOf.disc_ne_zero

/-- info: 'TDLean.Millennium.BSD.L_summable_of_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.L_summable_of_model
