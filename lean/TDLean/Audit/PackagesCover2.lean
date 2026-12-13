/-
  TDLean.Audit.PackagesCover2 -- axiom guards for `TDLean.Packages.CoqCover2`
  (phase 2: unnamed Coq results of `packages/DIM/` (chains, receipts, consensus, tokens, SNARK)). Tier L1.
-/

import TDLean.Packages.CoqCover2

/-- info: 'TDLean.Packages.CoqCover2.capSubset_refl_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.capSubset_refl_trans

/-- info: 'TDLean.Packages.CoqCover2.H_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.H_injective

/-- info: 'TDLean.Packages.CoqCover2.cost_linear' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.cost_linear

/-- info: 'TDLean.Packages.CoqCover2.chain_heads' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.chain_heads

/-- info: 'TDLean.Packages.CoqCover2.chainValid_cap_containment' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.chainValid_cap_containment

/-- info: 'TDLean.Packages.CoqCover2.receipt_unforgeable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.receipt_unforgeable

/-- info: 'TDLean.Packages.CoqCover2.delegation_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.delegation_safety

/-- info: 'TDLean.Packages.CoqCover2.chain_compose' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.chain_compose

/-- info: 'TDLean.Packages.CoqCover2.core_invariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.core_invariant

/-- info: 'TDLean.Packages.CoqCover2.verification_terminates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.verification_terminates

/-- info: 'TDLean.Packages.CoqCover2.birthday_bound_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.birthday_bound_list

/-- info: 'TDLean.Packages.CoqCover2.hash_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.hash_safety

/-- info: 'TDLean.Packages.CoqCover2.disjoint_sublists_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.disjoint_sublists_length

/-- info: 'TDLean.Packages.CoqCover2.find_common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.find_common

/-- info: 'TDLean.Packages.CoqCover2.honest_voter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.honest_voter

/-- info: 'TDLean.Packages.CoqCover2.qc_conflict_implies_equivocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.qc_conflict_implies_equivocation

/-- info: 'TDLean.Packages.CoqCover2.quorum_threshold_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.quorum_threshold_bound

/-- info: 'TDLean.Packages.CoqCover2.cas_abstract' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.cas_abstract

/-- info: 'TDLean.Packages.CoqCover2.counter_op_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.counter_op_facts

/-- info: 'TDLean.Packages.CoqCover2.tok_commitment_unique' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.tok_commitment_unique

/-- info: 'TDLean.Packages.CoqCover2.anon_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.anon_chain

/-- info: 'TDLean.Packages.CoqCover2.snark_threshold_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.snark_threshold_sound

/-- info: 'TDLean.Packages.CoqCover2.snark_depth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.snark_depth

/-- info: 'TDLean.Packages.CoqCover2.snark_hides_signers_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.snark_hides_signers_false

/-- info: 'TDLean.Packages.CoqCover2.sig_lemmas_underivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover2.sig_lemmas_underivable
