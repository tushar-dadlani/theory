/-
  TDLean.Audit.FactorWave15 -- axiom guards for: Factor wave 15: the Mobius function and Mobius inversion with no axioms
  (no Classical.choice, no propext, no Quot.sound).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureMobius

/-! ### Factor wave 15: the Mobius function and Mobius inversion with no axioms

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.Sym.mul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Sym.mul_comm

/-- info: 'TDLean.Factor.Pure.Sym.mul_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.Sym.mul_assoc

/-- info: 'TDLean.Factor.Pure.muSym_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muSym_respects

/-- info: 'TDLean.Factor.Pure.muSym_mul_disjoint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muSym_mul_disjoint

/-- info: 'TDLean.Factor.Pure.muSym_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muSym_single

/-- info: 'TDLean.Factor.Pure.muNat_eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muNat_eval

/-- info: 'TDLean.Factor.Pure.muNat_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muNat_one

/-- info: 'TDLean.Factor.Pure.muNat_prime_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muNat_prime_pow

/-- info: 'TDLean.Factor.Pure.muNat_prime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muNat_prime

/-- info: 'TDLean.Factor.Pure.muNat_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muNat_mul

/-- info: 'TDLean.Factor.Pure.muNat_first_ten' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.muNat_first_ten

/-- info: 'TDLean.Factor.Pure.val_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.val_mul

/-- info: 'TDLean.Factor.Pure.scale_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.scale_padd

/-- info: 'TDLean.Factor.Pure.lsum_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.lsum_append

/-- info: 'TDLean.Factor.Pure.lsum_consAll' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.lsum_consAll

/-- info: 'TDLean.Factor.Pure.mobius_box_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mobius_box_one

/-- info: 'TDLean.Factor.Pure.mobius_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mobius_box

/-- info: 'TDLean.Factor.Pure.musum_evals' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.musum_evals

/-- info: 'TDLean.Factor.Pure.mobius_inversion_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mobius_inversion_one

/-- info: 'TDLean.Factor.Pure.mobius_inversion' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mobius_inversion

/-- info: 'TDLean.Factor.Pure.divisors_12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.divisors_12

/-- info: 'TDLean.Factor.Pure.musum_12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.musum_12
