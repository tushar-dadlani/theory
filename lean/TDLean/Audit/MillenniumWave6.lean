/-
  TDLean.Audit.MillenniumWave6 -- axiom guards for the choice-free convergence of `L(E, s)` on
  `Re s > 5/2` in the Constructive reals (`TDLean/Millennium/BSDSeries.lean`) and the classical
  bridge `CF.aN = BSD.an` (`TDLean/Millennium/BSDSeriesBridge.lean`).
-/
import TDLean.Millennium.BSDSeriesBridge

-- Choice-free: no `Classical.choice` in this block.

/-- info: 'TDLean.Millennium.BSD.CF.succ_le_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.succ_le_pow

/-- info: 'TDLean.Millennium.BSD.CF.apkZ_sq_le_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apkZ_sq_le_cube

/-- info: 'TDLean.Millennium.BSD.CF.aN_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_sq_le

/-- info: 'TDLean.Millennium.BSD.CF.rpow_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.rpow_neg_one

/-- info: 'TDLean.Millennium.BSD.CF.norm_aN_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.norm_aN_le

/-- info: 'TDLean.Millennium.BSD.CF.lT_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.lT_dbound

/-- info: 'TDLean.Millennium.BSD.CF.Lfive_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.Lfive_spec

-- The bridge (classical tier).

/-- info: 'TDLean.Millennium.BSD.exp_ofNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.exp_ofNat

/-- info: 'TDLean.Millennium.BSD.aN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.aN_eq

/-- info: 'TDLean.Millennium.BSD.an_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.an_sq_le
