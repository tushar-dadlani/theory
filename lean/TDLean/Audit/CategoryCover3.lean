/-
  TDLean.Audit.CategoryCover3 -- axiom guards for `TDLean.Category.CoqCover3`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover3

/-- info: 'TDLean.Category.CoqCover3.tval_eq_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover3.tval_eq_dec

/-- info: 'TDLean.Category.CoqCover3.tva_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover3.tva_table

/-- info: 'TDLean.Category.CoqCover3.meet_join_absorption_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover3.meet_join_absorption_false

/-- info: 'TDLean.Category.CoqCover3.pred_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover3.pred_laws

/-- info: 'TDLean.Category.CoqCover3.fEquiv_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover3.fEquiv_facts

