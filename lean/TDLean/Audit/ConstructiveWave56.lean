/-
  TDLean.Audit.ConstructiveWave56 -- axiom guards for: Constructive ladder -- the Euler product
  in sieve form, with a rate.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEuler

/-! ### Constructive ladder -- `‖Π_{p ≤ Q+1} (1 − p^{−s}) ζ(s) − 1‖ ≤ 2(j+1)(Q+1)^{−1/(j+1)}`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.dvd_of_dvd_prime_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.dvd_of_dvd_prime_mul

/-- info: 'TDLean.Constructive.sdf_mul_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sdf_mul_prime

/-- info: 'TDLean.Constructive.sdf_succ_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sdf_succ_prime

/-- info: 'TDLean.Constructive.sdf_succ_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sdf_succ_comp

/-- info: 'TDLean.Constructive.R.lnat_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_add

/-- info: 'TDLean.Constructive.Cx.npow_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_mul

/-- info: 'TDLean.Constructive.Cx.esum_reindex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_reindex

/-- info: 'TDLean.Constructive.Cx.Zs_sieve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Zs_sieve

/-- info: 'TDLean.Constructive.Cx.euler_sieve' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.euler_sieve

/-- info: 'TDLean.Constructive.Cx.euler_product' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.euler_product
