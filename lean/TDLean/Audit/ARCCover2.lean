/-
  TDLean.Audit.ARCCover2 -- axiom guards for TDLean.ARC.CoqCover2
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover2

/-- info: 'TDLean.ARC.CoqCover2.NC.posEqb_refl_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.NC.posEqb_refl_eq

/-- info: 'TDLean.ARC.CoqCover2.NC.posInList_app_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.NC.posInList_app_cons

/-- info: 'TDLean.ARC.CoqCover2.NC.newNeighbors_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.NC.newNeighbors_le

/-- info: 'TDLean.ARC.CoqCover2.NC.flatMap_const_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.NC.flatMap_const_length

/-- info: 'TDLean.ARC.CoqCover2.NC.arrows_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.NC.arrows_total

/-- info: 'TDLean.ARC.CoqCover2.NC.n_axis_components_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.NC.n_axis_components_ok

/-- info: 'TDLean.ARC.CoqCover2.CR.familyPhase_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.CR.familyPhase_facts

/-- info: 'TDLean.ARC.CoqCover2.CR.detectComponentRule_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.CR.detectComponentRule_total

/-- info: 'TDLean.ARC.CoqCover2.CR.component_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.CR.component_facts

/-- info: 'TDLean.ARC.CoqCover2.CR.component_rules_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover2.CR.component_rules_ok
