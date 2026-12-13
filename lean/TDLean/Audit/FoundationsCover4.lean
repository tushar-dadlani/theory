/-
  TDLean.Audit.FoundationsCover4 -- axiom guards for `TDLean.Foundations.CoqCover4`
  (Phase 2 coverage of unnamed `00-foundations/` results). Every headline is at tier L1 or below.
-/
import TDLean.Foundations.CoqCover4

/-- info: 'TDLean.Foundations.CoqCover4.AxiomToProof.trace_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.AxiomToProof.trace_length

/-- info: 'TDLean.Foundations.CoqCover4.AxiomToProof.tactics_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.AxiomToProof.tactics_length

/-- info: 'TDLean.Foundations.CoqCover4.AxiomToProof.derive_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.AxiomToProof.derive_length

/-- info: 'TDLean.Foundations.CoqCover4.AxiomToProof.derive_nonempty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.AxiomToProof.derive_nonempty

/-- info: 'TDLean.Foundations.CoqCover4.AxiomToProof.full_proof_nonempty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.AxiomToProof.full_proof_nonempty

/-- info: 'TDLean.Foundations.CoqCover4.AxiomToProof.tables' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.AxiomToProof.tables

/-- info: 'TDLean.Foundations.CoqCover4.AxiomToProof.axiom_to_proof' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.AxiomToProof.axiom_to_proof

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.c2_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.c2_pos

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.div_pos_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.div_pos_lemma

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.dist_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.dist_symm

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.dist_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.dist_self

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.dist_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.dist_nonneg

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.travelTime_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.travelTime_nonneg

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.lightlike_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.lightlike_iff

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.signature_opposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.signature_opposition

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.mink_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.mink_weighted

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.causal_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.causal_trichotomy

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.rS_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.rS_pos

/-- info: 'TDLean.Foundations.CoqCover4.SpaceFromLight.bh_zones' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SpaceFromLight.bh_zones

/-- info: 'TDLean.Foundations.CoqCover4.SetWitnessing.nothing_table' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SetWitnessing.nothing_table

/-- info: 'TDLean.Foundations.CoqCover4.SetWitnessing.extend_strictly_deeper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SetWitnessing.extend_strictly_deeper

/-- info: 'TDLean.Foundations.CoqCover4.SetWitnessing.mod6_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SetWitnessing.mod6_facts

/-- info: 'TDLean.Foundations.CoqCover4.SetWitnessing.fermat_odd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SetWitnessing.fermat_odd

/-- info: 'TDLean.Foundations.CoqCover4.SetWitnessing.fermat_is_resonant_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SetWitnessing.fermat_is_resonant_false

/-- info: 'TDLean.Foundations.CoqCover4.SetWitnessing.fermat_is_resonant_of_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SetWitnessing.fermat_is_resonant_of_pos

/-- info: 'TDLean.Foundations.CoqCover4.SetWitnessing.orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SetWitnessing.orders

/-- info: 'TDLean.Foundations.CoqCover4.SetWitnessing.all_reachable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SetWitnessing.all_reachable

/-- info: 'TDLean.Foundations.CoqCover4.SyntaxEmergence.perturbations_vacuous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SyntaxEmergence.perturbations_vacuous

/-- info: 'TDLean.Foundations.CoqCover4.TwoDiagonalWitnesses.table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.TwoDiagonalWitnesses.table

/-- info: 'TDLean.Foundations.CoqCover4.TwoDiagonalWitnesses.attractor_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.TwoDiagonalWitnesses.attractor_unique

/-- info: 'TDLean.Foundations.CoqCover4.SelfCollapse.descent_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SelfCollapse.descent_table

/-- info: 'TDLean.Foundations.CoqCover4.SelfCollapse.complement_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SelfCollapse.complement_table

/-- info: 'TDLean.Foundations.CoqCover4.SelfCollapse.formal_anti_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Foundations.CoqCover4.SelfCollapse.formal_anti_collapse
