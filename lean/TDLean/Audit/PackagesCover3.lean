/-
  TDLean.Audit.PackagesCover3 -- axiom guards for `TDLean.Packages.CoqCover3`
  (phase 2: unnamed Coq results of `packages/DIM/` (CAS compute, reproducibility, arith, training)). Tier L1.
-/

import TDLean.Packages.CoqCover3

/-- info: 'TDLean.Packages.CoqCover3.cas_determinism' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.cas_determinism

/-- info: 'TDLean.Packages.CoqCover3.attest_produces_valid_receipt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.attest_produces_valid_receipt

/-- info: 'TDLean.Packages.CoqCover3.function_identity_binding' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.function_identity_binding

/-- info: 'TDLean.Packages.CoqCover3.cas_receipt_completeness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.cas_receipt_completeness

/-- info: 'TDLean.Packages.CoqCover3.memo_costs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.memo_costs

/-- info: 'TDLean.Packages.CoqCover3.cas_sig_underivable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.cas_sig_underivable

/-- info: 'TDLean.Packages.CoqCover3.repro_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.repro_injective

/-- info: 'TDLean.Packages.CoqCover3.prob_receipt_determinism' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.prob_receipt_determinism

/-- info: 'TDLean.Packages.CoqCover3.prob_chain_matches_replay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.prob_chain_matches_replay

/-- info: 'TDLean.Packages.CoqCover3.arithModeEqDec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.arithModeEqDec

/-- info: 'TDLean.Packages.CoqCover3.arith_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.arith_injective

/-- info: 'TDLean.Packages.CoqCover3.arith_chain_replay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.arith_chain_replay

/-- info: 'TDLean.Packages.CoqCover3.layer1_is_fixed_mode' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.layer1_is_fixed_mode

/-- info: 'TDLean.Packages.CoqCover3.gpuPrecisionEqDec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.gpuPrecisionEqDec

/-- info: 'TDLean.Packages.CoqCover3.training_injective' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.training_injective

/-- info: 'TDLean.Packages.CoqCover3.training_chain_replay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.training_chain_replay

/-- info: 'TDLean.Packages.CoqCover3.layer2_is_fixed_training_config' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.layer2_is_fixed_training_config

/-- info: 'TDLean.Packages.CoqCover3.float32_eq_float64' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.float32_eq_float64

/-- info: 'TDLean.Packages.CoqCover3.cpu_training_cross_hardware' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Packages.CoqCover3.cpu_training_cross_hardware
