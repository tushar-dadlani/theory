/-
  TDLean.Audit.TypeSysWave11 -- axiom guards for: TypeSys W11: certified primes.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.TypeSys.PrimeCert

/-! ### TypeSys W11: certified primes

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.TypeSys.PL.Pc.lift_num' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.lift_num

/-- info: 'TDLean.TypeSys.PL.Pc.inst_num' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.inst_num

/-- info: 'TDLean.TypeSys.PL.Pc.mc_conv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.mc_conv

/-- info: 'TDLean.TypeSys.PL.Pc.notD_conv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.notD_conv

/-- info: 'TDLean.TypeSys.PL.Pc.ok_conv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.ok_conv

/-- info: 'TDLean.TypeSys.PL.Pc.prime_conv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.prime_conv

/-- info: 'TDLean.TypeSys.PL.Pc.isPrime_conv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.isPrime_conv

/-- info: 'TDLean.TypeSys.PL.Pc.mcL_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.mcL_spec

/-- info: 'TDLean.TypeSys.PL.Pc.mcL_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.mcL_zero_iff

/-- info: 'TDLean.TypeSys.PL.Pc.okL_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.okL_spec

/-- info: 'TDLean.TypeSys.PL.Pc.primeL_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.primeL_spec

/-- info: 'TDLean.TypeSys.PL.Pc.sub_lift_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.sub_lift_id

/-- info: 'TDLean.TypeSys.PL.Pc.leibniz_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.leibniz_sound

/-- info: 'TDLean.TypeSys.PL.Pc.certifies' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.certifies

/-- info: 'TDLean.TypeSys.PL.Pc.isPrimeP_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.isPrimeP_check

/-- info: 'TDLean.TypeSys.PL.Pc.prime7_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.prime7_check

/-- info: 'TDLean.TypeSys.PL.Pc.prime7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.prime7

/-- info: 'TDLean.TypeSys.PL.Pc.prime13_check' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.prime13_check

/-- info: 'TDLean.TypeSys.PL.Pc.prime13' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.TypeSys.PL.Pc.prime13

