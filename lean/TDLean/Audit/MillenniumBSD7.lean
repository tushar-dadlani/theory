/-
  TDLean.Audit.MillenniumBSD7 -- axiom guards for BSD-3 (theta series as a `q`-series), choice-free:
  the Cauchy product of dominated series (`Constructive/CxCauchyMul`), sparse reindexing (`Constructive/CxSparse`),
  the coefficient identity `c_n = regB n + 2 Σ_{d+e=n} regA d regB e` (`Millennium/BSDThetaReg`) and
  `Ψ_B + 2Ψ_AΨ_B = Σ c_n q^n` in the tower (`Millennium/BSDThetaRegCx`); the glue of the theta and Mellin
  sides and the unconditional entire continuation and functional equation of `L(E, s)` (`Millennium/BSDThetaGlue`).
-/
import TDLean.Millennium.BSDThetaRegCx
import TDLean.Millennium.BSDThetaGlue

/-! ### BSD-3: the theta function as a `q`-series, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cmul_finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cmul_finite

/-- info: 'TDLean.Constructive.Cx.cmul_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cmul_lim

/-- info: 'TDLean.Constructive.Cx.esum_sparse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_sparse

/-- info: 'TDLean.Constructive.Cx.dbound_sparse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbound_sparse

/-- info: 'TDLean.Constructive.Cx.dLim_sparse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_sparse

/-- info: 'TDLean.Millennium.BSD.CF.regConv_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.regConv_eq

/-- info: 'TDLean.Millennium.BSD.CF.box_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.box_p

/-- info: 'TDLean.Millennium.BSD.CF.box_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.box_m

/-- info: 'TDLean.Millennium.BSD.CF.thetaCoeff_regD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.thetaCoeff_regD

/-- info: 'TDLean.Millennium.BSD.CF.thetaCoeff_reg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.thetaCoeff_reg

/-- info: 'TDLean.Millennium.BSD.CF.pexp_bound8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.pexp_bound8

/-- info: 'TDLean.Millennium.BSD.CF.qe_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.qe_dbound

/-- info: 'TDLean.Millennium.BSD.CF.thetaCoeff_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.thetaCoeff_bd

/-- info: 'TDLean.Millennium.BSD.CF.aconv_sAB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.aconv_sAB

/-- info: 'TDLean.Millennium.BSD.CF.theta_qseries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.theta_qseries

/-! ### The glue: `L(y² = x³ − x, s)` entire with functional equation, choice-free -/

/-- info: 'TDLean.Millennium.BSD.MCx.core_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.core_exp

/-- info: 'TDLean.Millennium.BSD.MCx.qB_tN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.qB_tN

/-- info: 'TDLean.Millennium.BSD.MCx.PhiE_qseries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PhiE_qseries

/-- info: 'TDLean.Millennium.BSD.MCx.psi_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.psi_term

/-- info: 'TDLean.Millennium.BSD.MCx.thA_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.thA_term

/-- info: 'TDLean.Millennium.BSD.MCx.PhiE_eq_Phi32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PhiE_eq_Phi32

/-- info: 'TDLean.Millennium.BSD.MCx.PhiE_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.PhiE_feq

/-- info: 'TDLean.Millennium.BSD.MCx.L_W32_continuation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_W32_continuation
