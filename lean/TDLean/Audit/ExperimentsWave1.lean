/-
  TDLean.Audit.ExperimentsWave1 -- axiom guards for: Experiments -- wave 1 (`experiments/plddt_spectral/coq/`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Experiments.PLDDT
import TDLean.Experiments.Gershgorin

/-! ### Experiments -- wave 1 (`experiments/plddt_spectral/coq/`)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Experiments.PLDDT.kd_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.kd_facts

/-- info: 'TDLean.Experiments.PLDDT.kd_extremes_unique' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.kd_extremes_unique

/-- info: 'TDLean.Experiments.PLDDT.hydroAt_bounded' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.hydroAt_bounded

/-- info: 'TDLean.Experiments.PLDDT.spec_length_radius_nonneg' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.spec_length_radius_nonneg

/-- info: 'TDLean.Experiments.PLDDT.tridiag_radius_interior' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.tridiag_radius_interior

/-- info: 'TDLean.Experiments.PLDDT.tridiag_stability_interior' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.tridiag_stability_interior

/-- info: 'TDLean.Experiments.PLDDT.rank_invariance' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.rank_invariance

/-- info: 'TDLean.Experiments.PLDDT.threshold_shift' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.threshold_shift

/-- info: 'TDLean.Experiments.PLDDT.stability_antitone' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.stability_antitone

/-- info: 'TDLean.Experiments.PLDDT.more_contacts_lowers_stability' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.more_contacts_lowers_stability

/-- info: 'TDLean.Experiments.PLDDT.predictsOrder_not_vacuous' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.predictsOrder_not_vacuous

/-- info: 'TDLean.Experiments.PLDDT.demo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.PLDDT.demo

/-- info: 'TDLean.Experiments.Gershgorin.gershgorin' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.Gershgorin.gershgorin

/-- info: 'TDLean.Experiments.Gershgorin.outside_all_discs' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.Gershgorin.outside_all_discs

/-- info: 'TDLean.Experiments.Gershgorin.all_stable_positive' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.Gershgorin.all_stable_positive

/-- info: 'TDLean.Experiments.Gershgorin.stability_pos_spectrum' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Experiments.Gershgorin.stability_pos_spectrum
