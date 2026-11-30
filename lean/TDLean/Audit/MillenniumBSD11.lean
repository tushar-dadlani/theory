/-
  TDLean.Audit.MillenniumBSD11 -- axiom guards for BSD-800 (`y² = x³ − 25x`, Cremona 800, the χ₅-twist of 32a2),
  choice-free: the twisted lattice identity, the χ₂₀ / χ₅ theta transformations, and the theta functional equation
  `Φ₈₀₀(−u) = −e^{2u} Φ₈₀₀(u)` (root number `−1`) of the Constructive tower (`Constructive/CxBSD800*`).
-/
import TDLean.Constructive.CxBSD800Ft
import TDLean.Millennium.BSD800ThetaGlue

/-! ### BSD-800: the theta transformation of `y² = x³ − 25x`, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.w5_idG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w5_idG

/-- info: 'TDLean.Constructive.Cx.w5_idF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w5_idF

/-- info: 'TDLean.Constructive.Cx.bzs2_five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs2_five

/-- info: 'TDLean.Constructive.Cx.lattice_tw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lattice_tw

/-- info: 'TDLean.Constructive.Cx.tau20_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tau20_mul

/-- info: 'TDLean.Constructive.Cx.epsO_one_chi20' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsO_one_chi20

/-- info: 'TDLean.Constructive.Cx.psi20_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi20_transform

/-- info: 'TDLean.Constructive.Cx.psi5_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi5_transform

/-- info: 'TDLean.Constructive.Cx.decG800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decG800

/-- info: 'TDLean.Constructive.Cx.decAS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decAS

/-- info: 'TDLean.Constructive.Cx.serAd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.serAd

/-- info: 'TDLean.Constructive.Cx.serAc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.serAc

/-- info: 'TDLean.Constructive.Cx.serHc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.serHc

/-- info: 'TDLean.Constructive.Cx.tw800' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tw800

/-- info: 'TDLean.Constructive.Cx.trPxx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.trPxx

/-- info: 'TDLean.Constructive.Cx.P800_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.P800_transform

/-- info: 'TDLean.Constructive.Cx.F800_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F800_transform

/-- info: 'TDLean.Constructive.Cx.Phi800_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Phi800_feq

/-- info: 'TDLean.Millennium.BSD.MCx.Phi800_eq_PhiN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi800_eq_PhiN

/-- info: 'TDLean.Millennium.BSD.MCx.c800_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c800_bd

/-- info: 'TDLean.Millennium.BSD.MCx.PhiN800_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PhiN800_feq

/-- info: 'TDLean.Millennium.BSD.MCx.Lam800_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam800_holo

/-- info: 'TDLean.Millennium.BSD.MCx.Lam800_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam800_symm

/-- info: 'TDLean.Millennium.BSD.MCx.Lam800_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam800_eq

/-- info: 'TDLean.Millennium.BSD.MCx.L_W800_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W800_continuation
