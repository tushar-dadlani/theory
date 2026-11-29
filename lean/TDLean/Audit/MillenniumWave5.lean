/-
  TDLean.Audit.MillenniumWave5 -- axiom guards for the choice-free BSD layer
  (`TDLean/Millennium/BSDCount.lean`, tier `[propext, Quot.sound]`) and its classical bridge to
  `BSD.ap`, `BSD.apk` (`TDLean/Millennium/BSDCountBridge.lean`).
-/
import TDLean.Millennium.BSDCountBridge

-- Choice-free: no `Classical.choice` in this block.

/-- info: 'TDLean.Millennium.BSD.CF.sumN_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sumN_swap

/-- info: 'TDLean.Millennium.BSD.CF.sumN_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sumN_single

/-- info: 'TDLean.Millennium.BSD.CF.count_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.count_le_two

/-- info: 'TDLean.Millennium.BSD.CF.zdvd_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.zdvd_mul

/-- info: 'TDLean.Millennium.BSD.CF.not_dvd_smooth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.not_dvd_smooth

/-- info: 'TDLean.Millennium.BSD.CF.exists_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.exists_inv

/-- info: 'TDLean.Millennium.BSD.CF.reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.reindex

/-- info: 'TDLean.Millennium.BSD.CF.short_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.short_identity

/-- info: 'TDLean.Millennium.BSD.CF.short_disc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.short_disc

/-- info: 'TDLean.Millennium.BSD.CF.cntY_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cntY_le_two

/-- info: 'TDLean.Millennium.BSD.CF.apZ_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apZ_bound

/-- info: 'TDLean.Millennium.BSD.CF.cntY_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cntY_eq

/-- info: 'TDLean.Millennium.BSD.CF.cntW_eq_sumS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cntW_eq_sumS

/-- info: 'TDLean.Millennium.BSD.CF.onCurve_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.onCurve_eq

/-- info: 'TDLean.Millennium.BSD.CF.cntW_eq_affN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cntW_eq_affN

/-- info: 'TDLean.Millennium.BSD.CF.short_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.short_good

/-- info: 'TDLean.Millennium.BSD.CF.dist_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.dist_sq

/-- info: 'TDLean.Millennium.BSD.CF.hasseZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.hasseZ

/-- info: 'TDLean.Millennium.BSD.CF.goodZ_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.goodZ_iff

/-- info: 'TDLean.Millennium.BSD.CF.apkZ_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apkZ_inv

/-- info: 'TDLean.Millennium.BSD.CF.apkZ_good_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apkZ_good_sq

/-- info: 'TDLean.Millennium.BSD.CF.apkZ_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apkZ_bad

/-- info: 'TDLean.Millennium.BSD.CF.apkZ_bad_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apkZ_bad_sq

-- The bridge (classical tier).

/-- info: 'TDLean.Millennium.BSD.cntW_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.cntW_eq

/-- info: 'TDLean.Millennium.BSD.apZ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.apZ_eq

/-- info: 'TDLean.Millennium.BSD.apkZ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.apkZ_eq

/-- info: 'TDLean.Millennium.BSD.ap_sq_le_cf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap_sq_le_cf
