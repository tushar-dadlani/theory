/-
  TDLean.Audit.MillenniumBSD20 -- axiom guards for the rank-2 BSD instance `E₄₁ : y² = x³ − 1681x`
  (the `χ₄₁`-twist of `32a2`, conductor `53792 = 2⁵ · 41²`, root number `+1`): the theta functional equation
  and the entire continuation of `L(E₄₁, s)`, choice-free (`Constructive/CxBSD41*`, `Millennium/BSD41Theta*`,
  `Millennium/BSD41Mellin*`, `Millennium/BSD41ThetaGlue`).
-/
import TDLean.Millennium.BSD41ThetaGlue

/-! ### The finite Fourier transform of the weight table -/

/-- info: 'TDLean.Constructive.Cx.rh41_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh41_all

/-- info: 'TDLean.Constructive.Cx.fourier41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fourier41

/-! ### Residue-class Poisson summation and the lattice transformation -/

/-- info: 'TDLean.Constructive.Cx.Ecl41_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ecl41_transform

/-- info: 'TDLean.Constructive.Cx.Ocl41_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ocl41_transform

/-- info: 'TDLean.Constructive.Cx.Lat41_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lat41_transform

/-- info: 'TDLean.Constructive.Cx.rot41_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot41_even

/-- info: 'TDLean.Constructive.Cx.c41L_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c41L_lin

/-! ### The coefficients and the functional equation -/

/-- info: 'TDLean.Millennium.BSD.MCx.c41_eq_L' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c41_eq_L

/-- info: 'TDLean.Millennium.BSD.MCx.c41_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c41_bd

/-- info: 'TDLean.Millennium.BSD.MCx.Phi_lat41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi_lat41

/-- info: 'TDLean.Millennium.BSD.MCx.Phi41_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Phi41_feq

/-- info: 'TDLean.Millennium.BSD.MCx.Lam41_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam41_continuation

/-- info: 'TDLean.Millennium.BSD.MCx.L_W41_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W41_continuation
