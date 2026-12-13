/-
  TDLean.Audit.ComplexityCover3 -- axiom guards for TDLean.Complexity.CoqCover3
  (unnamed complexity-sat results, phase 2). Tier L1 or below (propext, Classical.choice, Quot.sound).
-/
import TDLean.Complexity.CoqCover3

/-- info: 'TDLean.Complexity.CoqCover3.disc_always_effect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover3.disc_always_effect

/-- info: 'TDLean.Complexity.CoqCover3.pnpBoundary_P_equals_NP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover3.pnpBoundary_P_equals_NP

/-- info: 'TDLean.Complexity.CoqCover3.pnpBoundary_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover3.pnpBoundary_all

/-- info: 'TDLean.Complexity.CoqCover3.paperProof_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover3.paperProof_all

/-- info: 'TDLean.Complexity.CoqCover3.pvsnp_selfDual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover3.pvsnp_selfDual

/-- info: 'TDLean.Complexity.CoqCover3.bothAxes_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover3.bothAxes_all

/-- info: 'TDLean.Complexity.CoqCover3.triadicComplexity_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Complexity.CoqCover3.triadicComplexity_all
