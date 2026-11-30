/-
  TDLean.Audit.MillenniumBSD19 -- axiom guards for the coefficients of the rank-2 curve
  `y² = x³ − 1681x` (conductor `53792 = 2⁵ · 41²`, the `χ₄₁`-twist of `y² = x³ − x`):
  quadratic reciprocity for `41` by the Gauss sum in `ℤ[C₄₁]` (`Millennium/BSD41Recip`),
  `aₙ(W41) = χ₄₁(n) aₙ(W32)` (`Millennium/BSD41Coeff`), all choice-free; classical bridge to
  `BSD.an` and mathlib's Legendre symbol (`Millennium/BSD41CoeffBridge`).
-/
import TDLean.Millennium.BSD41CoeffBridge

/-! ### `χ₄₁`, the Gauss sum, reciprocity and the twisted coefficients

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF.chi41_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chi41_mul

/-- info: 'TDLean.Millennium.BSD.CF.chi41_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chi41_bound

/-- info: 'TDLean.Millennium.BSD.CF.chi41r_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chi41r_sq

/-- info: 'TDLean.Millennium.BSD.CF.chi41r_nsq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chi41r_nsq

/-- info: 'TDLean.Millennium.BSD.CF.GR41.commRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.GR41.commRing

/-- info: 'TDLean.Millennium.BSD.CF.GR41.GG41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.GR41.GG41

/-- info: 'TDLean.Millennium.BSD.CF.GR41.CG41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.GR41.CG41

/-- info: 'TDLean.Millennium.BSD.CF.GR41.pow_G41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.GR41.pow_G41

/-- info: 'TDLean.Millennium.BSD.CF.GR41.Gm41_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.GR41.Gm41_one

/-- info: 'TDLean.Millennium.BSD.CF.GR41.frob_G41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.GR41.frob_G41

/-- info: 'TDLean.Millennium.BSD.CF.pow41_chi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.pow41_chi

/-- info: 'TDLean.Millennium.BSD.CF.leg_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.leg_41

/-- info: 'TDLean.Millennium.BSD.CF.W41_disc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.W41_disc

/-- info: 'TDLean.Millennium.BSD.CF.ap_W41_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W41_phi

/-- info: 'TDLean.Millennium.BSD.CF.ap_W41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W41

/-- info: 'TDLean.Millennium.BSD.CF.apk_W41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.apk_W41

/-- info: 'TDLean.Millennium.BSD.CF.mulN_chi41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.mulN_chi41

/-- info: 'TDLean.Millennium.BSD.CF.aN_W41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_W41

/-- info: 'TDLean.Millennium.BSD.an_W41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.an_W41

/-- info: 'TDLean.Millennium.BSD.ap_W41'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap_W41'

/-- info: 'TDLean.Millennium.BSD.chi41_eq_legendreSym' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.chi41_eq_legendreSym
