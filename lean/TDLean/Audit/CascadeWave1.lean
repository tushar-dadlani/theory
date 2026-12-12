/-
  TDLean.Audit.CascadeWave1 -- axiom guards for: Cascade -- wave 1 (`cascade/`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Cascade.Tower
import TDLean.Cascade.Observable

/-! ### Cascade -- wave 1 (`cascade/`)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Cascade.vmeet_vjoin_vadd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.vmeet_vjoin_vadd

/-- info: 'TDLean.Cascade.orphan_broken' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.orphan_broken

/-- info: 'TDLean.Cascade.coh_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.coh_zero

/-- info: 'TDLean.Cascade.mem_reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.mem_reach_iff

/-- info: 'TDLean.Cascade.orphan_blocks_reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.orphan_blocks_reach

/-- info: 'TDLean.Cascade.Descends.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.Descends.trans

/-- info: 'TDLean.Cascade.coherent_descends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.coherent_descends

/-- info: 'TDLean.Cascade.cascade_upward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.cascade_upward

/-- info: 'TDLean.Cascade.cascade_root' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.cascade_root

/-- info: 'TDLean.Cascade.broken_iff_orphan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.broken_iff_orphan

/-- info: 'TDLean.Cascade.orphan_confines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.orphan_confines

/-- info: 'TDLean.Cascade.scale_invisible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.scale_invisible

/-- info: 'TDLean.Cascade.obsEq_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.obsEq_trans

/-- info: 'TDLean.Cascade.obsEq_equivalence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.obsEq_equivalence

/-- info: 'TDLean.Cascade.P2_not_observable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.P2_not_observable

/-- info: 'TDLean.Cascade.depletion_not_obs_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.depletion_not_obs_invariant

/-- info: 'TDLean.Cascade.scaling_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.scaling_preserves

/-- info: 'TDLean.Cascade.confinement_observable' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.confinement_observable

/-- info: 'TDLean.Cascade.broken_generator_absent_observably' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.broken_generator_absent_observably

/-- info: 'TDLean.Cascade.Example.wf_healthy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.Example.wf_healthy

/-- info: 'TDLean.Cascade.Example.wf_cancer' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.Example.wf_cancer

/-- info: 'TDLean.Cascade.Example.example_decided' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.Example.example_decided

/-- info: 'TDLean.Cascade.Example.cancer_TCA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.Example.cancer_TCA
