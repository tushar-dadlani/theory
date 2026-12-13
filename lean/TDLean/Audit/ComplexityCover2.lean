/-
  TDLean.Audit.ComplexityCover2 -- axiom guards for TDLean.Complexity.CoqCover2
  (unnamed complexity-sat results, phase 2). Tier L1 or below (propext, Classical.choice, Quot.sound).
-/
import TDLean.Complexity.CoqCover2

/-- info: 'TDLean.Complexity.CoqCover2.resize_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover2.resize_length

/-- info: 'TDLean.Complexity.CoqCover2.dagger_involutive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover2.dagger_involutive

/-- info: 'TDLean.Complexity.CoqCover2.xor_bits_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover2.xor_bits_length

/-- info: 'TDLean.Complexity.CoqCover2.sieve_small' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover2.sieve_small

/-- info: 'TDLean.Complexity.CoqCover2.assignment_pred_extensionality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover2.assignment_pred_extensionality

/-- info: 'TDLean.Complexity.CoqCover2.sieve_dag_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover2.sieve_dag_facts

/-- info: 'TDLean.Complexity.CoqCover2.full_merkle_dag_proof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover2.full_merkle_dag_proof

/-- info: 'TDLean.Complexity.CoqCover2.threeSAT_complete_cover' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover2.threeSAT_complete_cover
