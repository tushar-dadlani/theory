/-
  TDLean.Audit.ConstructiveWave601 -- axiom guards for: theta = theta0R + Im rho at rational heights and the Gram-interval estimate (W601).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaLink

/-! ### theta = theta0R + Im rho at rational heights and the Gram-interval estimate (W601)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.two_t_uq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_t_uq

/-- info: 'TDLean.Constructive.Cx.one_le_two_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_two_t

/-- info: 'TDLean.Constructive.Cx.one_le_vq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_vq

/-- info: 'TDLean.Constructive.Cx.vq_ofQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vq_ofQ

/-- info: 'TDLean.Constructive.Cx.arctan_two_t_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arctan_two_t_q

/-- info: 'TDLean.Constructive.Cx.arctan_two_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arctan_two_t

/-- info: 'TDLean.Constructive.Cx.theta0_eq_theta0R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0_eq_theta0R

/-- info: 'TDLean.Constructive.Cx.thetaRS_eq_theta0R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaRS_eq_theta0R

/-- info: 'TDLean.Constructive.Cx.thetaRS_sub_theta0R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaRS_sub_theta0R

/-- info: 'TDLean.Constructive.Cx.thetaRS_le_theta0R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thetaRS_le_theta0R

/-- info: 'TDLean.Constructive.Cx.theta0R_le_thetaRS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R_le_thetaRS

/-- info: 'TDLean.Constructive.Cx.sq_sub_nonneg_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sq_sub_nonneg_q

/-- info: 'TDLean.Constructive.Cx.theta0R_gram_trapezoid' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta0R_gram_trapezoid

