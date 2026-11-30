/-
  TDLean.Audit.MillenniumBSD9 -- axiom guards for BSD (rank 1, `y² = x³ − 25x`, Cremona 800): the
  coefficients are the `χ₅`-twist of those of `y² = x³ − x`. Choice-free: quadratic reciprocity for `5`
  by the Gauss sum in `ℤ[C₅]` and the axiom-free Frobenius (`Millennium/BSD800Recip`), and
  `aₙ(W800) = χ₅(n) aₙ(W32)` (`Millennium/BSD800Coeff`); classical bridge to `BSD.an`
  (`Millennium/BSD800CoeffBridge`).
-/
import TDLean.Millennium.BSD800CoeffBridge

/-! ### BSD-800: the twisted coefficients, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF.V5.pw_G5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.V5.pw_G5

/-- info: 'TDLean.Millennium.BSD.CF.V5.frob_G5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.V5.frob_G5

/-- info: 'TDLean.Millennium.BSD.CF.five_pow_chi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.five_pow_chi

/-- info: 'TDLean.Millennium.BSD.CF.leg_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.leg_five

/-- info: 'TDLean.Millennium.BSD.CF.chi5_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chi5_mul

/-- info: 'TDLean.Millennium.BSD.CF.chi5_pow' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chi5_pow

/-- info: 'TDLean.Millennium.BSD.CF.W800_disc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.W800_disc

/-- info: 'TDLean.Millennium.BSD.CF.ap_W800_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W800_phi

/-- info: 'TDLean.Millennium.BSD.CF.ap_W800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W800

/-- info: 'TDLean.Millennium.BSD.CF.apk_W800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apk_W800

/-- info: 'TDLean.Millennium.BSD.CF.mulN_chi5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.mulN_chi5

/-- info: 'TDLean.Millennium.BSD.CF.aN_W800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_W800

/-! ### Classical bridge -/

/-- info: 'TDLean.Millennium.BSD.an_W800' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.an_W800

/-- info: 'TDLean.Millennium.BSD.ap_W800'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap_W800'

/-- info: 'TDLean.Millennium.BSD.chi5_eq_legendreSym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.chi5_eq_legendreSym
