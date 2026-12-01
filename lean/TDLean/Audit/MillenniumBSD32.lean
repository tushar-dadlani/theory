/-
  TDLean.Audit.MillenniumBSD32 -- axiom guards for the **analytic side of `E_{pq} : y² = x³ − (pq)²x`**
  (`p ≠ q` odd primes):
  * `Millennium/BSDnCoeff`: `aₙ(W_{pq}) = (n/p)(n/q) aₙ(W32)` (`aN_Wpq`, `cPQ_eq_aN`), and the root number
    `χ_{pq}(−1) χ_{pq}(2) = 1` for `p ≡ q ≡ 3 (mod 8)` (`rootNPQ_eq_one`);
  * `Millennium/BSDnCont`: the entire continuation and functional equation of `Λ_{pq}`, conditional on the
    theta transformation `ThetaFEPQ` (`L_Wpq_cf_of_theta`).
-/
import TDLean.Millennium.BSDnCont

/-- info: 'TDLean.Millennium.BSD.CF.ap_Wpq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_Wpq

/-- info: 'TDLean.Millennium.BSD.CF.apk_Wpq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apk_Wpq

/-- info: 'TDLean.Millennium.BSD.CF.aN_Wpq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_Wpq

/-- info: 'TDLean.Millennium.BSD.CF.cPQ_eq_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cPQ_eq_aN

/-- info: 'TDLean.Millennium.BSD.CF.chiPQ_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chiPQ_two

/-- info: 'TDLean.Millennium.BSD.CF.chiPQ_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chiPQ_neg_one

/-- info: 'TDLean.Millennium.BSD.CF.rootNPQ_eq_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.rootNPQ_eq_one

/-- info: 'TDLean.Millennium.BSD.MCx.cPQ_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cPQ_bd

/-- info: 'TDLean.Millennium.BSD.MCx.L_Wpq_cf_of_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_Wpq_cf_of_theta
