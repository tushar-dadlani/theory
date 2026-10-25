/-
  TDLean.Audit.ConstructiveWave377 -- axiom guards for: Constructive ladder -- W377-378: psi - theta = O(sqrt N log^2 N); psi and theta uniformly within X exp(-c sqrt log X).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiTheta
import TDLean.Constructive.CxThetaRate

/-! ### Constructive ladder -- W377-378: psi - theta = O(sqrt N log^2 N); psi and theta uniformly within X exp(-c sqrt log X)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.cntE_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cntE_sum

/-- info: 'TDLean.Constructive.Cx.cntK_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cntK_split

/-- info: 'TDLean.Constructive.Cx.vonM_fsum_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vonM_fsum_swap

/-- info: 'TDLean.Constructive.Cx.psi_theta_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_theta_eq

/-- info: 'TDLean.Constructive.Cx.ppE_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ppE_le

/-- info: 'TDLean.Constructive.Cx.psi_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_theta

/-- info: 'TDLean.Constructive.Cx.psi_unif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_unif

/-- info: 'TDLean.Constructive.Cx.sandwich' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sandwich

/-- info: 'TDLean.Constructive.Cx.theta_unif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_unif

