/-
  TDLean.Audit.ConstructiveWave61 -- axiom guards for: Constructive ladder -- the Chebyshev bound
  `θ(N) ≤ 4N`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Chebyshev

/-! ### Constructive ladder -- `Π_{n<p≤2n} p ≤ 4ⁿ`; `θ(N) = Σ_{p≤N} log p ≤ 2N log 4 ≤ 4N`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.bin_mul_fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.bin_mul_fact

/-- info: 'TDLean.Constructive.bin_le_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.bin_le_two_pow

/-- info: 'TDLean.Constructive.prime_dvd_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.prime_dvd_mul

/-- info: 'TDLean.Constructive.prime_not_dvd_fact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.prime_not_dvd_fact

/-- info: 'TDLean.Constructive.prime_dvd_bin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.prime_dvd_bin

/-- info: 'TDLean.Constructive.prodP_dvd_bin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.prodP_dvd_bin

/-- info: 'TDLean.Constructive.prodP_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.prodP_le

/-- info: 'TDLean.Constructive.R.lg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lg_mul

/-- info: 'TDLean.Constructive.R.lg4_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lg4_le

/-- info: 'TDLean.Constructive.R.theta_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.theta_shift

/-- info: 'TDLean.Constructive.R.theta_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.theta_double

/-- info: 'TDLean.Constructive.R.theta_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.theta_pow2

/-- info: 'TDLean.Constructive.R.theta_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.theta_le

/-- info: 'TDLean.Constructive.R.chebyshev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.chebyshev
