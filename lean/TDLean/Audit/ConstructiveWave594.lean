/-
  TDLean.Audit.ConstructiveWave594 -- axiom guards for: The Riemann-Siegel theta, Z = e^{i theta} zeta, Gram points, and the Gram point g_647 (W594).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGram647
import TDLean.Constructive.CxThetaRS

/-! ### The Riemann-Siegel theta, Z = e^{i theta} zeta, Gram points, and the Gram point g_647 (W594)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.thetaRS_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaRS_box

/-- info: 'TDLean.Constructive.Cx.thetaRS_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaRS_closed

/-- info: 'TDLean.Constructive.Cx.thetaRS_rho_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaRS_rho_bd

/-- info: 'TDLean.Constructive.Cx.exp_polar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_polar

/-- info: 'TDLean.Constructive.Cx.zGam_polar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zGam_polar

/-- info: 'TDLean.Constructive.Cx.sqrt_zPf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sqrt_zPf

/-- info: 'TDLean.Constructive.Cx.Xi_Zrot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Xi_Zrot

/-- info: 'TDLean.Constructive.Cx.Zrot_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Zrot_im

/-- info: 'TDLean.Constructive.Cx.HZ_Zrot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HZ_Zrot

/-- info: 'TDLean.Constructive.Cx.Zrot_normSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Zrot_normSq

/-- info: 'TDLean.Constructive.Cx.cis_pi_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cis_pi_neg_one

/-- info: 'TDLean.Constructive.Cx.cis_nat_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cis_nat_pi

/-- info: 'TDLean.Constructive.Cx.zeta_real_at_gram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_real_at_gram

/-- info: 'TDLean.Constructive.Cx.gram_near_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gram_near_of

/-- info: 'TDLean.Constructive.Cx.phCxGram647_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phCxGram647_ok

/-- info: 'TDLean.Constructive.Cx.gramCxGram647' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gramCxGram647

