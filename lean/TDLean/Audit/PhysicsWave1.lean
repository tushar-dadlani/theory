/-
  TDLean.Audit.PhysicsWave1 -- axiom guards for: Physics -- wave 1 (`physics/`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Physics.Tables
import TDLean.Physics.Resonance
import TDLean.Physics.ThreeBody

/-! ### Physics -- wave 1 (`physics/`)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Physics.Tables.three_particle_types_annihilation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Tables.three_particle_types_annihilation

/-- info: 'TDLean.Physics.Tables.iin_not_identity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Tables.iin_not_identity

/-- info: 'TDLean.Physics.Tables.field3_eq_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Tables.field3_eq_mul

/-- info: 'TDLean.Physics.Tables.level3_assoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Tables.level3_assoc

/-- info: 'TDLean.Physics.Tables.metric5_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Tables.metric5_facts

/-- info: 'TDLean.Physics.Tables.su3_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Tables.su3_infinite

/-- info: 'TDLean.Physics.Tables.su3_not_finite_perm' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Tables.su3_not_finite_perm

/-- info: 'TDLean.Physics.Tables.gl3_f2_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Tables.gl3_f2_card

/-- info: 'TDLean.Physics.Resonance.joint_period_under_resonance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.joint_period_under_resonance

/-- info: 'TDLean.Physics.Resonance.period_iff_lcm_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.period_iff_lcm_dvd

/-- info: 'TDLean.Physics.Resonance.lcm_eq_of_resonance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.lcm_eq_of_resonance

/-- info: 'TDLean.Physics.Resonance.joint_period_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.joint_period_exact

/-- info: 'TDLean.Physics.Resonance.jointPhase_surjective_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.jointPhase_surjective_iff

/-- info: 'TDLean.Physics.Resonance.fills_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.fills_false

/-- info: 'TDLean.Physics.Resonance.separatrix_times_exist_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.separatrix_times_exist_false

/-- info: 'TDLean.Physics.Resonance.separatrix_times' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.separatrix_times

/-- info: 'TDLean.Physics.Resonance.godel_point_facts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.Resonance.godel_point_facts

/-- info: 'TDLean.Physics.ThreeBody.stable_cells_count_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.ThreeBody.stable_cells_count_false

/-- info: 'TDLean.Physics.ThreeBody.stable_cells_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.ThreeBody.stable_cells_count

/-- info: 'TDLean.Physics.ThreeBody.compose_ne_compose7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.ThreeBody.compose_ne_compose7

/-- info: 'TDLean.Physics.ThreeBody.compose_eq_compose7_off' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.ThreeBody.compose_eq_compose7_off

/-- info: 'TDLean.Physics.ThreeBody.compose_not_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.ThreeBody.compose_not_assoc

/-- info: 'TDLean.Physics.ThreeBody.system_stability_ne_resonant' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.ThreeBody.system_stability_ne_resonant

/-- info: 'TDLean.Physics.ThreeBody.classify_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.ThreeBody.classify_total

/-- info: 'TDLean.Physics.ThreeBody.total_force_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Physics.ThreeBody.total_force_zero
