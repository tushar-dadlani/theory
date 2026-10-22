/-
  TDLean.Audit.FactorWave13 -- axiom guards for: Factor wave 13: unique factorisation with no
  axioms (no Classical.choice, no propext, no Quot.sound); graphs are the positive integers.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Factor.PureUnique

/-! ### Factor wave 13: axiom-free unique factorisation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Factor.Pure.add_left_cancel'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.add_left_cancel'

/-- info: 'TDLean.Factor.Pure.mul_left_cancel'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.mul_left_cancel'

/-- info: 'TDLean.Factor.Pure.divmod_exists' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.divmod_exists

/-- info: 'TDLean.Factor.Pure.dvd_of_dvd_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.dvd_of_dvd_add

/-- info: 'TDLean.Factor.Pure.euclid_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.euclid_small

/-- info: 'TDLean.Factor.Pure.euclid_lemma' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.euclid_lemma

/-- info: 'TDLean.Factor.Pure.prime_dvd_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.prime_dvd_pow

/-- info: 'TDLean.Factor.Pure.prime_dvd_prime' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.prime_dvd_prime

/-- info: 'TDLean.Factor.Pure.not_dvd_evalFrom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.not_dvd_evalFrom

/-- info: 'TDLean.Factor.Pure.pow_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.pow_cancel

/-- info: 'TDLean.Factor.Pure.evalFrom_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.evalFrom_injective

/-- info: 'TDLean.Factor.Pure.eval_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_injective

/-- info: 'TDLean.Factor.Pure.eval_norm_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_norm_eq

/-- info: 'TDLean.Factor.Pure.cof_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.cof_spec

/-- info: 'TDLean.Factor.Pure.ofNatF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.ofNatF

/-- info: 'TDLean.Factor.Pure.ofNat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.ofNat

/-- info: 'TDLean.Factor.Pure.eval_ofNat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.eval_ofNat

/-- info: 'TDLean.Factor.Pure.norm_ofNat_eval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.norm_ofNat_eval

/-- info: 'TDLean.Factor.Pure.ofNat_360' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.ofNat_360

/-- info: 'TDLean.Factor.Pure.extends_iff_dvd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Factor.Pure.extends_iff_dvd
