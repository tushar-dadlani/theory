/-
  TDLean.Audit.MillenniumBSD34 -- axiom guards for **Birch's formula for `E_{pq} : y² = x³ − (pq)²x`**
  (`p ≠ q` odd primes):
  * `Millennium/BSDnGauss1`: the Jacobi Gauss sum mod `pq` by CRT: `τ_{pq} = χ_p(q)χ_q(p) τ_p τ_q` (`tauN_eq`),
    the twist identity `Σ_a χ_{pq}(a) e(am/pq) = χ_{pq}(m) τ_{pq}` for every `m` (`gaussN`),
    `τ_{pq}² = χ_p(−1)χ_q(−1) pq` (`tauN_sq`), `= pq` for `p ≡ q ≡ 3 mod 4` (`tauN_sq_pq`);
  * `Millennium/BSDnBirch1`: Birch's twist and formula for a general real character (`twistG`, `birchG`);
  * `Millennium/BSDnBirch2`: given `ThetaFEPQ`, `τ_{pq} (β/pq) Λ_{pq}(1) = S_{pq} Φ̂` (`birchPQ`),
    `S_{pq} ≠ 0 → Apart0 (Λ_{pq}(1))` (`LamPQ_one_apart`), `Λ_{pq}(1) = 0 ↔ S_{pq} = 0` (`LamPQ_one_zero_iff`).
-/
import TDLean.Millennium.BSDnBirch2

/-- info: 'TDLean.Millennium.BSD.MCx.perm_modN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.perm_modN

/-- info: 'TDLean.Millennium.BSD.MCx.crtN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.crtN

/-- info: 'TDLean.Millennium.BSD.MCx.eQ_crtN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.eQ_crtN

/-- info: 'TDLean.Millennium.BSD.MCx.eQ_splitN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.eQ_splitN

/-- info: 'TDLean.Millennium.BSD.MCx.chiP_invN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chiP_invN

/-- info: 'TDLean.Millennium.BSD.MCx.gaussN_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gaussN_K

/-- info: 'TDLean.Millennium.BSD.MCx.tauN_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tauN_eq

/-- info: 'TDLean.Millennium.BSD.MCx.gaussN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gaussN

/-- info: 'TDLean.Millennium.BSD.MCx.tauN_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tauN_sq

/-- info: 'TDLean.Millennium.BSD.MCx.tauN_sq_pq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tauN_sq_pq

/-- info: 'TDLean.Millennium.BSD.MCx.not_dvd_primeN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.not_dvd_primeN

/-- info: 'TDLean.Millennium.BSD.MCx.twistG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.twistG

/-- info: 'TDLean.Millennium.BSD.MCx.birchG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birchG

/-- info: 'TDLean.Millennium.BSD.MCx.SN_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.SN_esum

/-- info: 'TDLean.Millennium.BSD.MCx.LamPQ_one_PZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPQ_one_PZ

/-- info: 'TDLean.Millennium.BSD.MCx.birchPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birchPQ

/-- info: 'TDLean.Millennium.BSD.MCx.LamPQ_one_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPQ_one_apart

/-- info: 'TDLean.Millennium.BSD.MCx.tau_invN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tau_invN

/-- info: 'TDLean.Millennium.BSD.MCx.LamPQ_one_zero_of_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPQ_one_zero_of_S

/-- info: 'TDLean.Millennium.BSD.MCx.LamPQ_one_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPQ_one_zero_iff
