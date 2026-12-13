/-
  TDLean.Audit.CategoryCover22 -- axiom guards for `TDLean.Category.CoqCover22`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover22

/-- info: 'TDLean.Category.CoqCover22.pred_boolean_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover22.pred_boolean_laws

/-- info: 'TDLean.Category.CoqCover22.bforall_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover22.bforall_iff

/-- info: 'TDLean.Category.CoqCover22.bounded_quantifiers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover22.bounded_quantifiers

/-- info: 'TDLean.Category.CoqCover22.bounded_cylindric' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover22.bounded_cylindric

/-- info: 'TDLean.Category.CoqCover22.predicate_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover22.predicate_algebra

/-- info: 'TDLean.Category.CoqCover22.interval_algebra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover22.interval_algebra
