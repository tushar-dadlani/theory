/-
  TDLean.Audit.MillenniumBSD33 -- axiom guards for **the theta transformation of `E_{pq} : y² = x³ − (pq)²x`**
  (`p ≠ q` primes `≡ 3 mod 8`), proved unconditionally:
  * `Constructive/CxBSDnFour1`: the lattice Poisson identity for a general character table mod `M`
    (`fourierN`, `LatGN_transform`);
  * `Constructive/CxBSDnFour2`, `CxBSDnFour3`: CRT mod `pq` and the mod-`pq` Fourier input (`rhatPQ`, `scalePQ`);
  * `Millennium/BSDnTheta1`, `BSDnTheta2`: the rotation and the theta functional equation for a general table
    (`rotN_even`, `LatRotN`, `Phi_latN`, `PhiN_feq`);
  * `Millennium/BSDnTheta3`: `ThetaFEPQ_holds` and the unconditional continuation `L_Wpq_cf`.
-/
import TDLean.Millennium.BSDnTheta3

/-- info: 'TDLean.Constructive.Cx.That_valN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.That_valN

/-- info: 'TDLean.Constructive.Cx.fourierN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fourierN

/-- info: 'TDLean.Constructive.Cx.LatGN_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LatGN_transform

/-- info: 'TDLean.Constructive.Cx.eQ_splitN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eQ_splitN

/-- info: 'TDLean.Constructive.Cx.permN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.permN

/-- info: 'TDLean.Constructive.Cx.crtN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.crtN

/-- info: 'TDLean.Constructive.Cx.crt_prodN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.crt_prodN

/-- info: 'TDLean.Constructive.Cx.rhatPQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhatPQ

/-- info: 'TDLean.Constructive.Cx.scalePQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.scalePQ

/-- info: 'TDLean.Constructive.Cx.rotN_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rotN_even

/-- info: 'TDLean.Constructive.Cx.rotN_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rotN_odd

/-- info: 'TDLean.Millennium.BSD.MCx.LatRotN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LatRotN

/-- info: 'TDLean.Millennium.BSD.MCx.Phi_latN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi_latN

/-- info: 'TDLean.Millennium.BSD.MCx.PhiN_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PhiN_feq

/-- info: 'TDLean.Millennium.BSD.MCx.LatPQ_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LatPQ_transform

/-- info: 'TDLean.Millennium.BSD.MCx.chiMul2PQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chiMul2PQ

/-- info: 'TDLean.Millennium.BSD.MCx.cPQ_eq_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.cPQ_eq_L

/-- info: 'TDLean.Millennium.BSD.MCx.ThetaFEPQ_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.ThetaFEPQ_holds

/-- info: 'TDLean.Millennium.BSD.MCx.L_Wpq_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_Wpq_cf
