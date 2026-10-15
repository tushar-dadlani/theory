/-
  TDLean.Audit.NumberTheoryWave2 -- axiom guards for: Number theory -- wave 2 (crypto/ and number-systems/).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.NumberTheory.CRTIdempotents
import TDLean.NumberTheory.CyclicDistance
import TDLean.NumberTheory.RSA
import TDLean.NumberTheory.TrialDivision

/-! ### Number theory -- wave 2 (crypto/ and number-systems/)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.NumberTheory.CRTIdempotents.inv_Np_correct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CRTIdempotents.inv_Np_correct

/-- info: 'TDLean.NumberTheory.CRTIdempotents.inv_Nq_correct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CRTIdempotents.inv_Nq_correct

/-- info: 'TDLean.NumberTheory.CRTIdempotents.BEZOUT_IDEMPOTENT_STRUCTURE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CRTIdempotents.BEZOUT_IDEMPOTENT_STRUCTURE

/-- info: 'TDLean.NumberTheory.CRTIdempotents.idempotent_structure_mod_n' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CRTIdempotents.idempotent_structure_mod_n

/-- info: 'TDLean.NumberTheory.CRTIdempotents.crt_reconstruct_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CRTIdempotents.crt_reconstruct_unique

/-- info: 'TDLean.NumberTheory.TrialDivision.smallest_divisor_eq_minFac' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.smallest_divisor_eq_minFac

/-- info: 'TDLean.NumberTheory.TrialDivision.smallest_divisor_prime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.smallest_divisor_prime

/-- info: 'TDLean.NumberTheory.TrialDivision.factor_correct' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.factor_correct

/-- info: 'TDLean.NumberTheory.TrialDivision.prime_smallest_divisor' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.prime_smallest_divisor

/-- info: 'TDLean.NumberTheory.TrialDivision.f_minimality_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.f_minimality_false

/-- info: 'TDLean.NumberTheory.TrialDivision.f_ordered_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.f_ordered_false

/-- info: 'TDLean.NumberTheory.TrialDivision.minimality_composite' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.minimality_composite

/-- info: 'TDLean.NumberTheory.TrialDivision.liouville_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.liouville_iff

/-- info: 'TDLean.NumberTheory.TrialDivision.liouville_semiprime' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.liouville_semiprime

/-- info: 'TDLean.NumberTheory.TrialDivision.semiprime_i_phase_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.semiprime_i_phase_false

/-- info: 'TDLean.NumberTheory.TrialDivision.prime_gcd_trivial_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.prime_gcd_trivial_false

/-- info: 'TDLean.NumberTheory.TrialDivision.prime_gcd_trivial' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.prime_gcd_trivial

/-- info: 'TDLean.NumberTheory.TrialDivision.prime_mod3' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.prime_mod3

/-- info: 'TDLean.NumberTheory.TrialDivision.prime_sq_mod3_is_1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.TrialDivision.prime_sq_mod3_is_1

/-- info: 'TDLean.NumberTheory.RSA.pow_modEq_self' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.RSA.pow_modEq_self

/-- info: 'TDLean.NumberTheory.RSA.rsa_correct' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.RSA.rsa_correct

/-- info: 'TDLean.NumberTheory.RSA.rsa_correct_totient' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.RSA.rsa_correct_totient

/-- info: 'TDLean.NumberTheory.RSA.rsa_decrypt_encrypt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.RSA.rsa_decrypt_encrypt

/-- info: 'TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant_false' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant_false

/-- info: 'TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant

/-- info: 'TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant_mod' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CyclicDistance.cyclic_dist_shift_invariant_mod

/-- info: 'TDLean.NumberTheory.CyclicDistance.one_tenth_not_dyadic' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.NumberTheory.CyclicDistance.one_tenth_not_dyadic

