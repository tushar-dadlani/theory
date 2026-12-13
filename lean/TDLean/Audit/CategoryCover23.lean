/-
  TDLean.Audit.CategoryCover23 -- axiom guards for `TDLean.Category.CoqCover23`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover23

/-- info: 'TDLean.Category.CoqCover23.sol_basics' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover23.sol_basics

/-- info: 'TDLean.Category.CoqCover23.choice_chain' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover23.choice_chain

/-- info: 'TDLean.Category.CoqCover23.pullback_boolean' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover23.pullback_boolean

/-- info: 'TDLean.Category.CoqCover23.d4_involutions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover23.d4_involutions

/-- info: 'TDLean.Category.CoqCover23.natTransform_inhabited' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover23.natTransform_inhabited
