/-
  TDLean.Audit.PackagesWave1 -- axiom guards for: Packages -- wave 1 (`packages/`: GHS, DIM, Stratum).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Packages.GHS
import TDLean.Packages.DIM
import TDLean.Packages.Stratum

/-! ### Packages -- wave 1 (`packages/`: GHS, DIM, Stratum)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Packages.GHS.selfDual_involutive' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.selfDual_involutive

/-- info: 'TDLean.Packages.GHS.selfDual_fixed_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.selfDual_fixed_iff

/-- info: 'TDLean.Packages.GHS.affineInv_fixed_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.affineInv_fixed_iff

/-- info: 'TDLean.Packages.GHS.fixed_point_preserved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.fixed_point_preserved

/-- info: 'TDLean.Packages.GHS.affine_conj' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.affine_conj

/-- info: 'TDLean.Packages.GHS.lens_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.lens_conj

/-- info: 'TDLean.Packages.GHS.self_dual_fixed_point' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.self_dual_fixed_point

/-- info: 'TDLean.Packages.GHS.unitPerturbation_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.unitPerturbation_false

/-- info: 'TDLean.Packages.GHS.ghs_metaTheorem' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.ghs_metaTheorem

/-- info: 'TDLean.Packages.GHS.gForward_eq_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.gForward_eq_mul

/-- info: 'TDLean.Packages.GHS.inverseZero_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.inverseZero_iff

/-- info: 'TDLean.Packages.GHS.fibre_cards' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.fibre_cards

/-- info: 'TDLean.Packages.GHS.compose7_not_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.compose7_not_assoc

/-- info: 'TDLean.Packages.GHS.all_on_critical_line' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.all_on_critical_line

/-- info: 'TDLean.Packages.GHS.zone_partition' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.zone_partition

/-- info: 'TDLean.Packages.GHS.shared_observer_shared_cause' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.GHS.shared_observer_shared_cause

/-- info: 'TDLean.Packages.DIM.snark_signer_anonymity_false' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.snark_signer_anonymity_false

/-- info: 'TDLean.Packages.DIM.snark_no_keypair' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.snark_no_keypair

/-- info: 'TDLean.Packages.DIM.preimage_hard_inconsistent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.preimage_hard_inconsistent

/-- info: 'TDLean.Packages.DIM.signature_axioms_degenerate' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.signature_axioms_degenerate

/-- info: 'TDLean.Packages.DIM.binding_not_derivable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.binding_not_derivable

/-- info: 'TDLean.Packages.DIM.quorum_intersection' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.quorum_intersection

/-- info: 'TDLean.Packages.DIM.quorum_honest_overlap' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.quorum_honest_overlap

/-- info: 'TDLean.Packages.DIM.finite_key_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.finite_key_choice

/-- info: 'TDLean.Packages.DIM.cas_has_preimage' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.cas_has_preimage

/-- info: 'TDLean.Packages.DIM.caps_never_grow' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.caps_never_grow

/-- info: 'TDLean.Packages.DIM.chain_length_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.DIM.chain_length_bounded

/-- info: 'TDLean.Packages.Stratum.stratum_basics' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.Stratum.stratum_basics

/-- info: 'TDLean.Packages.Stratum.complete_system' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.Stratum.complete_system

/-- info: 'TDLean.Packages.Stratum.preservation_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.Stratum.preservation_false
