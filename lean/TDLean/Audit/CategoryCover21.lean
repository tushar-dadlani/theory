/-
  TDLean.Audit.CategoryCover21 -- axiom guards for `TDLean.Category.CoqCover21`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover21

/-- info: 'TDLean.Category.CoqCover21.categoryInterval_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover21.categoryInterval_facts

/-- info: 'TDLean.Category.CoqCover21.capsule_correspondence' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover21.capsule_correspondence

/-- info: 'TDLean.Category.CoqCover21.unified_monad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover21.unified_monad

/-- info: 'TDLean.Category.CoqCover21.sol_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover21.sol_facts
