/-
  TDLean.Audit.ConstructiveWave64 -- axiom guards for: Constructive ladder -- the von Mangoldt
  function and `Σ_{d ∣ n} Λ(d) = log n` (path B to `−ζ'/ζ`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.VonMangoldt

/-! ### Constructive ladder -- `v_q(qm) = v_q(m) + 1`; `Σ_p v_p(n) log p = log n`;
`Σ_{d∣n} Λ(d) = log n`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.nsum_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.nsum_swap

/-- info: 'TDLean.Constructive.nsum_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.nsum_single

/-- info: 'TDLean.Constructive.nsum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.nsum_shift

/-- info: 'TDLean.Constructive.exists_prime_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.exists_prime_dvd

/-- info: 'TDLean.Constructive.prime_dvd_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.prime_dvd_pow

/-- info: 'TDLean.Constructive.prime_eq_of_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.prime_eq_of_dvd

/-- info: 'TDLean.Constructive.dvd_cancel' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.dvd_cancel

/-- info: 'TDLean.Constructive.dvd_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.dvd_other

/-- info: 'TDLean.Constructive.vp_self' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.vp_self

/-- info: 'TDLean.Constructive.vp_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.vp_other

/-- info: 'TDLean.Constructive.vp_gt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.vp_gt

/-- info: 'TDLean.Constructive.vcoef_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.vcoef_mul

/-- info: 'TDLean.Constructive.divisor_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.divisor_count

/-- info: 'TDLean.Constructive.R.fsum_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_add

/-- info: 'TDLean.Constructive.R.fsum_tail'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_tail'

/-- info: 'TDLean.Constructive.R.fsum_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_swap

/-- info: 'TDLean.Constructive.R.fsum_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_single

/-- info: 'TDLean.Constructive.R.fsum_natmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_natmul

/-- info: 'TDLean.Constructive.R.fsum_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_smul

/-- info: 'TDLean.Constructive.R.fsum_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_ge

/-- info: 'TDLean.Constructive.R.vsum_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.vsum_mul

/-- info: 'TDLean.Constructive.R.vsum_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.vsum_one

/-- info: 'TDLean.Constructive.R.vsum_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.vsum_log

/-- info: 'TDLean.Constructive.R.vonM_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.vonM_nonneg

/-- info: 'TDLean.Constructive.R.vonM_divisor_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.vonM_divisor_sum

/-- info: 'TDLean.Constructive.R.vonM_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.vonM_le
