/-
  TDLean.Audit.BSDp1TunnellWave1 -- axiom guards for BSDp1TunnellOrbit and BSDp1Tunnell: the sign-orbit
  count `c(n) ≡ 4(#{x² + 16u² = n} + #{x² + 32z² = n}) + [n = □] (mod 8)` on exact ℤ³ counts,
  `#{x² + 16u² = p} = 1` for primes `p ≡ 1 (mod 8)` (choice-free Fermat), `c(p) ≡ 4 (mod 8)` for
  `p ≠ x² + 32y²`, and `LamP_one_ne_of_Tunnell`; and BSDp1TunnellSqrt (`isqrtN` exact below 2⁶⁴,
  `Th3h.cT = cTT` there, `LamP_one_ne_of_predS`) -- exactly `[propext, Quot.sound]` (or fewer).
-/
import TDLean.Millennium.BSDp1TunnellSqrt

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.TunO.sumN_symmT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.sumN_symmT

/-- info: 'TDLean.Millennium.BSD.TunO.sumN_evenT' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.sumN_evenT

/-- info: 'TDLean.Millennium.BSD.TunO.sumN_multT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.sumN_multT

/-- info: 'TDLean.Millennium.BSD.TunO.repDT_decomp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.repDT_decomp

/-- info: 'TDLean.Millennium.BSD.TunO.Ty0_eq_Tz0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.Ty0_eq_Tz0

/-- info: 'TDLean.Millennium.BSD.TunO.cTT_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.cTT_eq

/-- info: 'TDLean.Millennium.BSD.TunO.T3_eight_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.T3_eight_par

/-- info: 'TDLean.Millennium.BSD.TunO.cTT_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.cTT_mod8

/-- info: 'TDLean.Millennium.BSD.TunO.q16_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.q16_unique

/-- info: 'TDLean.Millennium.BSD.TunO.q16_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.q16_exists

/-- info: 'TDLean.Millennium.BSD.TunO.Q16_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.Q16_prime

/-- info: 'TDLean.Millennium.BSD.TunO.cTT_mod8_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.cTT_mod8_prime

/-- info: 'TDLean.Millennium.BSD.TunO.cTT_samples' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.cTT_samples

/-- info: 'TDLean.Millennium.BSD.TunO.S_mod32_of_Tunnell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.S_mod32_of_Tunnell

/-- info: 'TDLean.Millennium.BSD.TunO.S_ne_of_Tunnell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.S_ne_of_Tunnell

/-- info: 'TDLean.Millennium.BSD.TunO.LamP_one_ne_of_Tunnell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.LamP_one_ne_of_Tunnell

/-- info: 'TDLean.Millennium.BSD.TunO.sqrtAux_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.sqrtAux_ok

/-- info: 'TDLean.Millennium.BSD.TunO.isqrtN_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.isqrtN_ok

/-- info: 'TDLean.Millennium.BSD.TunO.zCnt_eq_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.zCnt_eq_sum

/-- info: 'TDLean.Millennium.BSD.TunO.repW_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.repW_eq

/-- info: 'TDLean.Millennium.BSD.TunO.cT_eq_cTT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.cT_eq_cTT

/-- info: 'TDLean.Millennium.BSD.TunO.predS_eq_predST' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.predS_eq_predST

/-- info: 'TDLean.Millennium.BSD.TunO.Tunnell_of_predS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.Tunnell_of_predS

/-- info: 'TDLean.Millennium.BSD.TunO.LamP_one_ne_of_predS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.TunO.LamP_one_ne_of_predS
