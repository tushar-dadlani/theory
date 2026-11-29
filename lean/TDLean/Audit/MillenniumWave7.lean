/-
  TDLean.Audit.MillenniumWave7 -- axiom guards for `|a_p| ≤ 1` at bad primes
  (`TDLean/Millennium/BSDBad.lean`) and the choice-free convergence of `L(E, s)` on `Re s > 3/2`
  (`TDLean/Millennium/BSDSharp.lean`).
-/
import TDLean.Millennium.BSDSharp

-- Choice-free: no `Classical.choice` in this file.

/-- info: 'TDLean.Millennium.BSD.CF.sqc_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sqc_le_two

/-- info: 'TDLean.Millennium.BSD.CF.exists_inv'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.exists_inv'

/-- info: 'TDLean.Millennium.BSD.CF.sqc_mul_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sqc_mul_sq

/-- info: 'TDLean.Millennium.BSD.CF.sqc_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sqc_zero

/-- info: 'TDLean.Millennium.BSD.CF.sqc_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sqc_sum

/-- info: 'TDLean.Millennium.BSD.CF.singular_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.singular_factor

/-- info: 'TDLean.Millennium.BSD.CF.sum_sqc_singular' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sum_sqc_singular

/-- info: 'TDLean.Millennium.BSD.CF.apZ_bad_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apZ_bad_five

/-- info: 'TDLean.Millennium.BSD.CF.disc_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.disc_red

/-- info: 'TDLean.Millennium.BSD.CF.cntW_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cntW_red

/-- info: 'TDLean.Millennium.BSD.CF.apZ_bad_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apZ_bad_small

/-- info: 'TDLean.Millennium.BSD.CF.apZ_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apZ_bad

/-- info: 'TDLean.Millennium.BSD.CF.succ_pow_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.succ_pow_mul_le

/-- info: 'TDLean.Millennium.BSD.CF.succ_pow_le_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.succ_pow_le_two_pow

/-- info: 'TDLean.Millennium.BSD.CF.apkZ_sq_le_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apkZ_sq_le_all

/-- info: 'TDLean.Millennium.BSD.CF.local_maj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.local_maj

/-- info: 'TDLean.Millennium.BSD.CF.mulN_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.mulN_pow

/-- info: 'TDLean.Millennium.BSD.CF.aN_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_pow_le

/-- info: 'TDLean.Millennium.BSD.CF.le_of_sqi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.le_of_sqi_le

/-- info: 'TDLean.Millennium.BSD.CF.sqi_rpow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sqi_rpow

/-- info: 'TDLean.Millennium.BSD.CF.rpow_neg_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.rpow_neg_nat

/-- info: 'TDLean.Millennium.BSD.CF.key_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.key_bound

/-- info: 'TDLean.Millennium.BSD.CF.lT_dbound_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.lT_dbound_sharp

/-- info: 'TDLean.Millennium.BSD.CF.Lsharp_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.Lsharp_spec

/-- info: 'TDLean.Millennium.BSD.CF.small_bad_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.small_bad_two

/-- info: 'TDLean.Millennium.BSD.CF.small_bad_three' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.small_bad_three
