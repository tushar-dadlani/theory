/-
  TDLean.Audit.MillenniumBSDpBirch -- axiom guards for **Birch's formula for `L(E_p, 1)`, `E_p : y² = x³ − p²x`,
  uniform in the odd prime `p`** (`Millennium/BSDpZeroCx1–4`, `BSDpBirch`): the Gauss sum `τ_p` (`τ_p² = χ_p(−1)p`,
  `Σ_a χ_p(a)e(am/p) = χ_p(m)τ_p`), Birch's twist, the cusp limits at every `4a/p`, `τ_p (β/p) Λ_p(1) = S_p Φ̂`
  (root number `1`), and `Λ_p(1) = 0 ↔ S_p = 0`.
-/
import TDLean.Millennium.BSDpBirch

/-- info: 'TDLean.Millennium.BSD.MCx.fibP_mulP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.fibP_mulP

/-- info: 'TDLean.Millennium.BSD.MCx.gaussP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gaussP

/-- info: 'TDLean.Millennium.BSD.MCx.tauP_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tauP_sq

/-- info: 'TDLean.Millennium.BSD.MCx.IvCP_one_PZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvCP_one_PZ

/-- info: 'TDLean.Millennium.BSD.MCx.PZ_smallP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PZ_smallP

/-- info: 'TDLean.Millennium.BSD.MCx.PZ_foldP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PZ_foldP

/-- info: 'TDLean.Millennium.BSD.MCx.twistP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.twistP

/-- info: 'TDLean.Millennium.BSD.MCx.kapO_someP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.kapO_someP

/-- info: 'TDLean.Millennium.BSD.MCx.kappa_specP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.kappa_specP

/-- info: 'TDLean.Millennium.BSD.MCx.cuspP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cuspP

/-- info: 'TDLean.Millennium.BSD.MCx.PhZ41_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PhZ41_re

/-- info: 'TDLean.Millennium.BSD.MCx.birchQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birchQ

/-- info: 'TDLean.Millennium.BSD.MCx.tauP_sqP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tauP_sqP

/-- info: 'TDLean.Millennium.BSD.MCx.gaussPP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gaussPP

/-- info: 'TDLean.Millennium.BSD.MCx.birchP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birchP

/-- info: 'TDLean.Millennium.BSD.MCx.birchP_I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.birchP_I

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_one_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_one_apart

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_one_zero_of_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_one_zero_of_S

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_one_zero_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_one_zero_iff

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_one_zero41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_one_zero41

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_one_apart3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_one_apart3

/-- info: 'TDLean.Millennium.BSD.MCx.S3_eqP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.S3_eqP
