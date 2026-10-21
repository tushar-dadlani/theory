/-
  TDLean.Audit.FactorWave2 -- axiom guards for: Factor wave 2: choice-free prime enumeration.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.Primes

/-! ### Factor wave 2: choice-free prime enumeration

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.bfind_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.bfind_spec

/-- info: 'TDLean.Factor.bfind_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.bfind_least

/-- info: 'TDLean.Factor.primeB_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.primeB_iff

/-- info: 'TDLean.Factor.prime_dvd_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.prime_dvd_mul

/-- info: 'TDLean.Factor.ldiv_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.ldiv_prime

/-- info: 'TDLean.Factor.exists_prime_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.exists_prime_gt

/-- info: 'TDLean.Factor.nextPrime_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.nextPrime_spec

/-- info: 'TDLean.Factor.nextPrime_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.nextPrime_least

/-- info: 'TDLean.Factor.nthPrime_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.nthPrime_prime

/-- info: 'TDLean.Factor.nthPrime_strictMono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.nthPrime_strictMono

/-- info: 'TDLean.Factor.nthPrime_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.nthPrime_injective

/-- info: 'TDLean.Factor.nthPrime_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.nthPrime_ge

/-- info: 'TDLean.Factor.nthPrime_surj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.nthPrime_surj

