/-
  TDLean.Audit.ARCCover11 -- axiom guards for TDLean.ARC.CoqCover11
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover11

/-- info: 'TDLean.ARC.CoqCover11.revAux_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.revAux_eq

/-- info: 'TDLean.ARC.CoqCover11.listRev_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.listRev_facts

/-- info: 'TDLean.ARC.CoqCover11.flipH_eq_map_listRev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.flipH_eq_map_listRev

/-- info: 'TDLean.ARC.CoqCover11.transforms_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.transforms_nil

/-- info: 'TDLean.ARC.CoqCover11.familyPhase_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.familyPhase_table

/-- info: 'TDLean.ARC.CoqCover11.detectGeometric_flipH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.detectGeometric_flipH

/-- info: 'TDLean.ARC.CoqCover11.applyGeometric_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.applyGeometric_table

/-- info: 'TDLean.ARC.CoqCover11.familyToGunit_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.familyToGunit_total

/-- info: 'TDLean.ARC.CoqCover11.isInvolution_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.isInvolution_table

/-- info: 'TDLean.ARC.CoqCover11.isInvolution_semantic' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.isInvolution_semantic

/-- info: 'TDLean.ARC.CoqCover11.geometric_transforms_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.geometric_transforms_ok

/-- info: 'TDLean.ARC.CoqCover11.tasks_parse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.tasks_parse

/-- info: 'TDLean.ARC.CoqCover11.bench_involutions' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover11.bench_involutions
