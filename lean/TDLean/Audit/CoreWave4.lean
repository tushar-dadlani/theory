/-
  TDLean.Audit.CoreWave4 -- axiom guards for: Constructive arithmetic core -- Euclid's lemma inside the core.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Core.Euclid
import TDLean.Core.EuclidCore
import TDLean.Core.Factorisation

/-! ### Constructive arithmetic core -- Euclid's lemma inside the core

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Core.EuclidCore.euclid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.EuclidCore.euclid

/-- info: 'TDLean.Core.EuclidCore.prime_dvd_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.EuclidCore.prime_dvd_prod

/-- info: 'TDLean.Core.EuclidCore.eq_of_prime_dvd_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.EuclidCore.eq_of_prime_dvd_prime

/-- info: 'TDLean.Core.EuclidCore.prodNat_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.EuclidCore.prodNat_perm

/-- info: 'TDLean.Core.EuclidCore.two_le_prodNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.EuclidCore.two_le_prodNat

/-- info: 'TDLean.Core.EuclidCore.perm_cons_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.EuclidCore.perm_cons_erase

/-- info: 'TDLean.Core.EuclidCore.unique_factorisation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.EuclidCore.unique_factorisation

/-- info: 'TDLean.Core.Euclid.isPrimeNat_of_isPrimeCollection' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Euclid.isPrimeNat_of_isPrimeCollection

/-- info: 'TDLean.Core.Euclid.divides_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Euclid.divides_iff

/-- info: 'TDLean.Core.Euclid.collection_euclid' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Euclid.collection_euclid

/-- info: 'TDLean.Core.Euclid.count_gridList_prodNat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Euclid.count_gridList_prodNat

/-- info: 'TDLean.Core.Factorisation.FactorGrid.primes_core' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.FactorGrid.primes_core

/-- info: 'TDLean.Core.Factorisation.FactorGrid.counts_unique_core' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.FactorGrid.counts_unique_core

/-- info: 'TDLean.Core.Factorisation.FactorGrid.unique_core' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Core.Factorisation.FactorGrid.unique_core


/-! ### Independence from mathlib's prime theory

The axiom guards above cannot see WHICH lemmas a proof uses. This check walks the full constant
dependency closure of each headline and fails the build if it reaches `Nat.Prime`,
`Nat.Prime.dvd_mul` or anything named `primeFactorsList` (mathlib's Euclid and unique
factorisation). `FactorGrid.unique` (Factorisation.lean) does reach them; the `_core` versions
must not. -/

open Lean Elab Command in
/-- All constants a declaration depends on, through types and values. -/
partial def coreDepClosure (env : Environment) (n : Name) (acc : NameSet) : NameSet := Id.run do
  if acc.contains n then return acc
  let mut acc := acc.insert n
  match env.find? n with
  | none => return acc
  | some ci =>
    let mut refs := ci.type.getUsedConstants
    if let some v := ci.value? then refs := refs ++ v.getUsedConstants
    for r in refs do acc := coreDepClosure env r acc
    return acc

open Lean Elab Command in
/-- `#no_prime_theory n` reports which mathlib prime-theory constants `n` depends on. -/
elab "#no_prime_theory " id:ident : command => do
  let s := coreDepClosure (← getEnv) id.getId {}
  let bad := s.toList.filter fun n =>
    let t := n.toString
    t == "Nat.Prime" || t == "Nat.Prime.dvd_mul" || (t.splitOn "primeFactorsList").length > 1
  logInfo m!"prime-theory dependencies: {bad}"

/-- info: prime-theory dependencies: [] -/
#guard_msgs in
#no_prime_theory TDLean.Core.Euclid.collection_euclid

/-- info: prime-theory dependencies: [] -/
#guard_msgs in
#no_prime_theory TDLean.Core.Factorisation.FactorGrid.unique_core

/-- info: prime-theory dependencies: [] -/
#guard_msgs in
#no_prime_theory TDLean.Core.EuclidCore.unique_factorisation
