/-
  TDLean.Audit.CategoryCover20 -- axiom guards for `TDLean.Category.CoqCover20`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover20

/-- info: 'TDLean.Category.CoqCover20.formalCategory_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover20.formalCategory_facts

/-- info: 'TDLean.Category.CoqCover20.meta_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover20.meta_facts

/-- info: 'TDLean.Category.CoqCover20.coq_is_incomplete_holds' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover20.coq_is_incomplete_holds

/-- info: 'TDLean.Category.CoqCover20.formal_category_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover20.formal_category_false

/-- info: 'TDLean.Category.CoqCover20.computation_category' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover20.computation_category

/-- info: 'TDLean.Category.CoqCover20.certified_diff_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover20.certified_diff_facts
