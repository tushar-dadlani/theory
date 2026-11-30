/-
  TDLean.Audit.MillenniumBSD15 -- axiom guards for BSD (rank 2, `y² = x³ − 17x`, conductor 9248): the
  L-series coefficients are the CM lattice sum `thetaCoeff17 n = Σ_{α primary, N α = n} Re(χ̄(α) α)`,
  `χ(α) = (17/α)₄`. Choice-free: quartic Gauss sums in `ℤ[i][ℤ/p]` and Frobenius mod 17
  (`Millennium/BSD17CoeffGR`, `…Chi`, `…Gauss`, `…Jac`), quartic reciprocity for `17`
  (`…Recip`), Jacobsthal sums mod `p` (`…Phi`), Hecke relations (`…Hecke`), `aₙ(W17) = c₁₇(n)`
  (`…Main`); classical bridge to `BSD.an` (`Millennium/BSD17CoeffBridge`).
-/
import TDLean.Millennium.BSD17CoeffBridge

/-! ### BSD-17: the Hecke-character coefficients, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.CF.W17_disc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.W17_disc

/-- info: 'TDLean.Millennium.BSD.CF.t17_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.t17_mul

/-- info: 'TDLean.Millennium.BSD.CF.psi17_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.psi17_mul

/-- info: 'TDLean.Millennium.BSD.CF.psi17_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.psi17_conj

/-- info: 'TDLean.Millennium.BSD.CF.psi17_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.psi17_int

/-- info: 'TDLean.Millennium.BSD.CF.psi17_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.psi17_dvd

/-- info: 'TDLean.Millennium.BSD.CF.thetaCoeff17_eq_box' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.thetaCoeff17_eq_box

/-- info: 'TDLean.Millennium.BSD.CF.GR17.commRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.GR17.commRing

/-- info: 'TDLean.Millennium.BSD.CF.frob17_sum' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.frob17_sum

/-- info: 'TDLean.Millennium.BSD.CF.GR17.gauss_coeff17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.GR17.gauss_coeff17

/-- info: 'TDLean.Millennium.BSD.CF.chiG17_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chiG17_rho

/-- info: 'TDLean.Millennium.BSD.CF.chiG17_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chiG17_mul

/-- info: 'TDLean.Millennium.BSD.CF.chiG17_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chiG17_sq

/-- info: 'TDLean.Millennium.BSD.CF.g17_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.g17_pow

/-- info: 'TDLean.Millennium.BSD.CF.g17_frob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.g17_frob

/-- info: 'TDLean.Millennium.BSD.CF.J17_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.J17_cong

/-- info: 'TDLean.Millennium.BSD.CF.J17_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.J17_norm

/-- info: 'TDLean.Millennium.BSD.CF.J17_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.J17_rho

/-- info: 'TDLean.Millennium.BSD.CF.chk17_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.chk17_all

/-- info: 'TDLean.Millennium.BSD.CF.tab17_of_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tab17_of_cong

/-- info: 'TDLean.Millennium.BSD.CF.recip17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.recip17

/-- info: 'TDLean.Millennium.BSD.CF.binom17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.binom17

/-- info: 'TDLean.Millennium.BSD.CF.powsum17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.powsum17

/-- info: 'TDLean.Millennium.BSD.CF.powsum17_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.powsum17_poly

/-- info: 'TDLean.Millennium.BSD.CF.phi_cong17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.phi_cong17

/-- info: 'TDLean.Millennium.BSD.CF.ap_W17_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W17_phi

/-- info: 'TDLean.Millennium.BSD.CF.ap_W17_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W17_cong

/-- info: 'TDLean.Millennium.BSD.CF.jacobsthal17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.jacobsthal17

/-- info: 'TDLean.Millennium.BSD.CF.ap_W17_pin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W17_pin

/-- info: 'TDLean.Millennium.BSD.CF.tcP17_hecke1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP17_hecke1

/-- info: 'TDLean.Millennium.BSD.CF.tcP17_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.tcP17_pow

/-- info: 'TDLean.Millennium.BSD.CF.ap_W17_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W17_three

/-- info: 'TDLean.Millennium.BSD.CF.aN_W17_eq_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_W17_eq_of

/-- info: 'TDLean.Millennium.BSD.CF.psi17_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.psi17_cases

/-- info: 'TDLean.Millennium.BSD.CF.ap_W17' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.ap_W17

/-- info: 'TDLean.Millennium.BSD.CF.aN_W17_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aN_W17_eq

/-- info: 'TDLean.Millennium.BSD.an_W17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.an_W17

/-- info: 'TDLean.Millennium.BSD.ap_W17'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap_W17'
