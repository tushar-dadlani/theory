/-
  TDLean.Audit.ARCCover10 -- axiom guards for TDLean.ARC.CoqCover10
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover10

/-- info: 'TDLean.ARC.CoqCover10.mem_allPositions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.mem_allPositions

/-- info: 'TDLean.ARC.CoqCover10.forall_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.forall_pos

/-- info: 'TDLean.ARC.CoqCover10.posEqb_refl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.posEqb_refl_eq

/-- info: 'TDLean.ARC.CoqCover10.transpose_flipH_non_commute' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.transpose_flipH_non_commute

/-- info: 'TDLean.ARC.CoqCover10.fiber_totals' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.fiber_totals

/-- info: 'TDLean.ARC.CoqCover10.fiber_id_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.fiber_id_acts

/-- info: 'TDLean.ARC.CoqCover10.fiber_compose_acts_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.fiber_compose_acts_all

/-- info: 'TDLean.ARC.CoqCover10.fiber_compose_acts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.fiber_compose_acts

/-- info: 'TDLean.ARC.CoqCover10.fiber_morphisms_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.fiber_morphisms_ok

/-- info: 'TDLean.ARC.CoqCover10.demosToTransforms_append_lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.demosToTransforms_append_lookup

/-- info: 'TDLean.ARC.CoqCover10.serialize_round_trips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.serialize_round_trips

/-- info: 'TDLean.ARC.CoqCover10.homomorphism_instances' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover10.homomorphism_instances
