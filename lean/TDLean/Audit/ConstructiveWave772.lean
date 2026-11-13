/-
  TDLean.Audit.ConstructiveWave772 -- axiom guards for: The sign in Speiser's identity on the critical line, for `t ≥ 100`: a sharp digamma estimate
  (`Cx.psi_stir_sharp`: `‖ψ(w) − φ′(w)‖ ≤ 8(m+1)/(A+1)` once `‖e^{ρ(z) − ρ(w)} − 1‖ ≤ 1/(A+1)` on the box around
  `w`; `Cx.rho_ratio_sharp` supplies that from the sharp bounds on Stirling's series high up), the box of
  radius `1/5` around `¼ + it/2` inside Stirling's region (`Cx.line_boxS`), `Re φ′(w) ≥ Re log w − 2/‖w‖`
  (`Cx.phDD_re_low`, `Cx.lg_re_low`), hence `Re ψ(¼ + it/2) ≥ 3.9 − 2/49 − 160/71` (`Cx.psi_line_low`) and
  `2·Re ζ′/ζ(½ + it) ≤ −1/3` for `t ≥ 100` wherever `ζ(½ + it)` is apart from `0` (`Cx.speiser_sign`).
  The threshold `100` is the method's (Stirling's region), not the true one (≈ 6.29, not proved); the line
  only; Speiser's theorem (box version, equivalence with RH) is not proved; not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpeiserSign

/-! ### W772

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sub_le_of_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sub_le_of_near

/-- info: 'TDLean.Constructive.R.near_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.near_tri

/-- info: 'TDLean.Constructive.Cx.ss_alg0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_alg0

/-- info: 'TDLean.Constructive.Cx.ss_alg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_alg1

/-- info: 'TDLean.Constructive.Cx.ss_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_alg2

/-- info: 'TDLean.Constructive.Cx.ss_alg3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_alg3

/-- info: 'TDLean.Constructive.Cx.ss_alg4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_alg4

/-- info: 'TDLean.Constructive.Cx.ss_alg5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_alg5

/-- info: 'TDLean.Constructive.Cx.ss_alg6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_alg6

/-- info: 'TDLean.Constructive.Cx.ss_ph' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ss_ph

/-- info: 'TDLean.Constructive.Cx.re_sub_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_sub_near

/-- info: 'TDLean.Constructive.Cx.psi_stir_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_stir_sharp

/-- info: 'TDLean.Constructive.Cx.rhoS_eqv_A' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoS_eqv_A

/-- info: 'TDLean.Constructive.Cx.rhoS_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoS_sharp

/-- info: 'TDLean.Constructive.Cx.exp_near_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_near_one

/-- info: 'TDLean.Constructive.Cx.rho_ratio_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho_ratio_sharp

/-- info: 'TDLean.Constructive.Cx.line_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_im

/-- info: 'TDLean.Constructive.Cx.line_boxS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_boxS

/-- info: 'TDLean.Constructive.Cx.inv_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_small

/-- info: 'TDLean.Constructive.Cx.phDD_re_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phDD_re_low

/-- info: 'TDLean.Constructive.Cx.lg_re_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_re_low

/-- info: 'TDLean.Constructive.Cx.lpiS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpiS

/-- info: 'TDLean.Constructive.Cx.lpi_le_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lpi_le_S

/-- info: 'TDLean.Constructive.Cx.exp39_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp39_le

/-- info: 'TDLean.Constructive.Cx.exp64_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp64_le

/-- info: 'TDLean.Constructive.Cx.expRho_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expRho_le

/-- info: 'TDLean.Constructive.Cx.psiLow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiLow

/-- info: 'TDLean.Constructive.Cx.psi_line_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_line_low

/-- info: 'TDLean.Constructive.Cx.speiser_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.speiser_sign
