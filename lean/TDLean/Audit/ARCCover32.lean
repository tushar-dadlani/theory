/-
  TDLean.Audit.ARCCover32 -- axiom guards for TDLean.ARC.CoqCover32
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover32

/-- info: 'TDLean.ARC.CoqCover32.deserialize_serialize_row_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover32.deserialize_serialize_row_grid

/-- info: 'TDLean.ARC.CoqCover32.concat_list_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover32.concat_list_facts

/-- info: 'TDLean.ARC.CoqCover32.taskConcat_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover32.taskConcat_table
