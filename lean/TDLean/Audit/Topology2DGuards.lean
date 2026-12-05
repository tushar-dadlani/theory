/-
  TDLean.Audit.Topology2DGuards -- axiom guards for the 2D combinatorial topology pilot
  (`TDLean.Topology2D.*`): χ ≤ 2 and χ = 2 ↔ H₁(F₂) = 0 (`LinAlg`), invariance of the reduction
  invariant under bistellar moves (`Moves`), the reduction to ∂Δ³ and the 2D Poincaré theorem
  in Euler characteristic form (`Sphere`), the Boolean surface checker (`Check`) and the
  `decide +kernel` examples (`Examples`).

  Whitespace-lax so the guards do not depend on line wrapping.
-/
import TDLean.Topology2D.Examples

/-- info: 'TDLean.Topology2D.tet_bv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.tet_bv

/-- info: 'TDLean.Topology2D.inv_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.inv_same

/-- info: 'TDLean.Topology2D.plink_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.plink_of

/-- info: 'TDLean.Topology2D.pconn_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.pconn_of

/-- info: 'TDLean.Topology2D.chi_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.chi_le_two

/-- info: 'TDLean.Topology2D.acyc_of_chi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.acyc_of_chi

/-- info: 'TDLean.Topology2D.chi_ge_of_acyc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.chi_ge_of_acyc

/-- info: 'TDLean.Topology2D.acyc_iff_chi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.acyc_iff_chi

/-- info: 'TDLean.Topology2D.inv_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.inv_flip

/-- info: 'TDLean.Topology2D.inv_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.inv_rem

/-- info: 'TDLean.Topology2D.tetL_tet0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.tetL_tet0

/-- info: 'TDLean.Topology2D.sep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.sep

/-- info: 'TDLean.Topology2D.flip_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.flip_case

/-- info: 'TDLean.Topology2D.deg3_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.deg3_case

/-- info: 'TDLean.Topology2D.reduce_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.reduce_step

/-- info: 'TDLean.Topology2D.reduce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.reduce

/-- info: 'TDLean.Topology2D.sphere_of_acyc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.sphere_of_acyc

/-- info: 'TDLean.Topology2D.sphere_of_chi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.sphere_of_chi

/-- info: 'TDLean.Topology2D.chi_of_acyc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.chi_of_acyc

/-- info: 'TDLean.Topology2D.chi_le_two'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.chi_le_two'

/-- info: 'TDLean.Topology2D.sphere_iff_chi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.sphere_iff_chi

/-- info: 'TDLean.Topology2D.surfB_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.surfB_sound

/-- info: 'TDLean.Topology2D.tet0_surf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.tet0_surf

/-- info: 'TDLean.Topology2D.tet0_chi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.tet0_chi

/-- info: 'TDLean.Topology2D.octa_surf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.octa_surf

/-- info: 'TDLean.Topology2D.octa_chi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.octa_chi

/-- info: 'TDLean.Topology2D.icosa_surf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.icosa_surf

/-- info: 'TDLean.Topology2D.icosa_chi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.icosa_chi

/-- info: 'TDLean.Topology2D.torus7_surf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.torus7_surf

/-- info: 'TDLean.Topology2D.torus7_chi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.torus7_chi

/-- info: 'TDLean.Topology2D.octa_sphere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.octa_sphere

/-- info: 'TDLean.Topology2D.icosa_sphere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.icosa_sphere

/-- info: 'TDLean.Topology2D.torus7_not_acyc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Topology2D.torus7_not_acyc
