/-
  TDLean.Audit.MillenniumBSD22 -- axiom guards for the rank-2 BSD instance `E₄₁ : y² = x³ − 1681x`
  (conductor `53792`, root number `+1`): the Dirichlet series is `L(W41, s)`, `Λ = LamTwo 40`, the sign table of
  `c41 n` (`n ≤ 250`), the certificate `Re Λ''(1) ≥ 100`, and the package `BSD_W41_cf`
  (`Millennium/BSD41LTwoCx`, `BSD41LTwoSign`, `BSD41ContCx`, `BSD41Cx`).
-/
import TDLean.Millennium.BSD41Cx

/-! ### The sign table of `c41` -/

/-- info: 'TDLean.Millennium.BSD.MCx.thetaCoeff_box16_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.thetaCoeff_box16_41

/-- info: 'TDLean.Millennium.BSD.MCx.c41_mod4_41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c41_mod4_41

/-- info: 'TDLean.Millennium.BSD.MCx.hneg41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hneg41

/-! ### The second-derivative certificate, generic in the coefficients -/

/-- info: 'TDLean.Millennium.BSD.MCx.HInt_re_shift3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.HInt_re_shift3

/-- info: 'TDLean.Millennium.BSD.MCx.term0LB3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0LB3

/-- info: 'TDLean.Millennium.BSD.MCx.term0_ge41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.term0_ge41

/-- info: 'TDLean.Millennium.BSD.MCx.Cc41_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Cc41_ge

/-- info: 'TDLean.Millennium.BSD.MCx.IvC41''_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC41''_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.LamTwo''_one_ge41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamTwo''_one_ge41

/-! ### The coefficients of `W41` and `Λ = LamTwo 40` -/

/-- info: 'TDLean.Millennium.BSD.MCx.chi41v_chi41r' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chi41v_chi41r

/-- info: 'TDLean.Millennium.BSD.MCx.c41_W41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c41_W41

/-- info: 'TDLean.Millennium.BSD.MCx.LB_W41' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LB_W41

/-- info: 'TDLean.Millennium.BSD.MCx.L_W41_cont'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W41_cont'

/-- info: 'TDLean.Millennium.BSD.MCx.Lam41_LamTwo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam41_LamTwo

/-- info: 'TDLean.Millennium.BSD.MCx.Lam41_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam41_hasDeriv

/-! ### The package -/

/-- info: 'TDLean.Millennium.BSD.MCx.c41_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.c41_one

/-- info: 'TDLean.Millennium.BSD.MCx.Lam41''_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Lam41''_one_ge

/-- info: 'TDLean.Millennium.BSD.MCx.BSD_W41_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.BSD_W41_cf
