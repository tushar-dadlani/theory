/-
  TDLean.Audit.MillenniumBSD3 -- axiom guards for BSD-3: Gauss's formula for `a_p` of the
  CM curve `y² = x³ − x`, choice-free (`Millennium/BSDGauss*.lean`).

  `a_p = 0` at every prime `p ≡ 3 (mod 4)`; **`a_p = 2a` at every prime `p ≡ 1 (mod 4)`** for
  every `p = a² + b²` with `b` even and `a + b ≡ 1 (mod 4)` (`gauss_formula`), via Euler's
  criterion, Jacobsthal's identity `a_p² + B² = 4p`, `a_p ≡ 3 − p (mod 8)` and uniqueness of
  two-squares representations; Fermat's two-squares theorem as a by-product. Also the earlier
  kernel checks below 100.
-/
import TDLean.Millennium.BSDGaussMain

/-! ### BSD-3: Gauss's formula, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF.flt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.flt

/-- info: 'TDLean.Millennium.BSD.CF.neg_one_not_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.neg_one_not_sq

/-- info: 'TDLean.Millennium.BSD.CF.sqc_pm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sqc_pm

/-- info: 'TDLean.Millennium.BSD.CF.ap_W32_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W32_three

/-- info: 'TDLean.Millennium.BSD.CF.gaussAt_of_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.gaussAt_of_chk

/-- info: 'TDLean.Millennium.BSD.CF.gauss_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.gauss_small

/-- info: 'TDLean.Millennium.BSD.CF.gauss_reps_small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.gauss_reps_small

/-- info: 'TDLean.Millennium.BSD.CF.sumZ_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sumZ_perm

/-- info: 'TDLean.Millennium.BSD.CF.sumZ_inv_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sumZ_inv_split

/-- info: 'TDLean.Millennium.BSD.CF.invp_invp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.invp_invp

/-- info: 'TDLean.Millennium.BSD.CF.sumZ_affine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sumZ_affine

/-- info: 'TDLean.Millennium.BSD.CF.euler_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.euler_sq

/-- info: 'TDLean.Millennium.BSD.CF.euler_leg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.euler_leg

/-- info: 'TDLean.Millennium.BSD.CF.leg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.leg_mul

/-- info: 'TDLean.Millennium.BSD.CF.leg_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.leg_neg_one

/-- info: 'TDLean.Millennium.BSD.CF.sum_leg_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sum_leg_quad

/-- info: 'TDLean.Millennium.BSD.CF.sum_leg_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sum_leg_sq

/-- info: 'TDLean.Millennium.BSD.CF.ap_eq_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_eq_phi

/-- info: 'TDLean.Millennium.BSD.CF.sum_phi_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sum_phi_sq

/-- info: 'TDLean.Millennium.BSD.CF.phi_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.phi_scale

/-- info: 'TDLean.Millennium.BSD.CF.jacobsthal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.jacobsthal

/-- info: 'TDLean.Millennium.BSD.CF.ap_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_mod8

/-- info: 'TDLean.Millennium.BSD.CF.two_sq_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.two_sq_unique

/-- info: 'TDLean.Millennium.BSD.CF.sign_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sign_mod8

/-- info: 'TDLean.Millennium.BSD.CF.gauss_formula' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.gauss_formula

/-- info: 'TDLean.Millennium.BSD.CF.fermat_two_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.fermat_two_sq

/-- info: 'TDLean.Millennium.BSD.CF.gauss_theorem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.gauss_theorem
