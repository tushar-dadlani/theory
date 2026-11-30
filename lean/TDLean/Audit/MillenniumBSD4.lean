/-
  TDLean.Audit.MillenniumBSD4 -- axiom guards for BSD-3 (theta series): the L-series coefficients
  of `y² = x³ − x` are the coefficients of the CM theta series
  `Σ_{a ≡ 1 (4), c} (−1)^c a q^{a² + 4c²}` (`Millennium/BSDThetaCoeff.lean`), choice-free;
  the `Finset` form and `BSD.an` corollary (`BSDThetaCoeffBridge.lean`) are classical.
-/
import TDLean.Millennium.BSDThetaCoeffBridge

/-! ### BSD-3: theta coefficients, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF.tcBox_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcBox_reindex

/-- info: 'TDLean.Millennium.BSD.CF.prim_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.prim_mul

/-- info: 'TDLean.Millennium.BSD.CF.prim_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.prim_scale

/-- info: 'TDLean.Millennium.BSD.CF.tcP_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP_scale

/-- info: 'TDLean.Millennium.BSD.CF.tcP_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP_pi

/-- info: 'TDLean.Millennium.BSD.CF.tc_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tc_split

/-- info: 'TDLean.Millennium.BSD.CF.tcP_hecke1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP_hecke1

/-- info: 'TDLean.Millennium.BSD.CF.tcR_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcR_zero

/-- info: 'TDLean.Millennium.BSD.CF.tcR_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcR_mul

/-- info: 'TDLean.Millennium.BSD.CF.sq_dvd3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sq_dvd3

/-- info: 'TDLean.Millennium.BSD.CF.tcP3_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP3_zero

/-- info: 'TDLean.Millennium.BSD.CF.tcP3_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP3_mul

/-- info: 'TDLean.Millennium.BSD.CF.tcP2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP2

/-- info: 'TDLean.Millennium.BSD.CF.thetaCoeff_eq_tcP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.thetaCoeff_eq_tcP

/-- info: 'TDLean.Millennium.BSD.CF.apkZ_W32_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apkZ_W32_two

/-- info: 'TDLean.Millennium.BSD.CF.goodZ_W32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.goodZ_W32

/-- info: 'TDLean.Millennium.BSD.CF.tcP_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP_pow

/-- info: 'TDLean.Millennium.BSD.CF.mulN_prime_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.mulN_prime_pow

/-- info: 'TDLean.Millennium.BSD.CF.aN_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_split

/-- info: 'TDLean.Millennium.BSD.CF.tc_decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tc_decomp

/-- info: 'TDLean.Millennium.BSD.CF.tcP_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP_one

/-- info: 'TDLean.Millennium.BSD.CF.aN_W32_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_W32_eq

/-! ### Classical bridge -/

/-- info: 'TDLean.Millennium.BSD.thetaCoeff_eq_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.thetaCoeff_eq_finset

/-- info: 'TDLean.Millennium.BSD.an_W32_eq_theta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.an_W32_eq_theta

