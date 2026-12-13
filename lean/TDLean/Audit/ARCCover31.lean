/-
  TDLean.Audit.ARCCover31 -- axiom guards for TDLean.ARC.CoqCover31
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover31

/-- info: 'TDLean.ARC.CoqCover31.deserialize_serialize_row_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover31.deserialize_serialize_row_grid

/-- info: 'TDLean.ARC.CoqCover31.task_identity_laws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover31.task_identity_laws

/-- info: 'TDLean.ARC.CoqCover31.compose_laws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover31.compose_laws

/-- info: 'TDLean.ARC.CoqCover31.task_power_zero_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover31.task_power_zero_one

/-- info: 'TDLean.ARC.CoqCover31.taskCategory_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover31.taskCategory_table
