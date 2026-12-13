/-
  TDLean.Audit.CategoryCover26 -- axiom guards for `TDLean.Category.CoqCover26`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover26

/-- info: 'TDLean.Category.CoqCover26.toInt_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover26.toInt_mul

/-- info: 'TDLean.Category.CoqCover26.fieldOp_comm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover26.fieldOp_comm

/-- info: 'TDLean.Category.CoqCover26.nif_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover26.nif_table

/-- info: 'TDLean.Category.CoqCover26.nif_roles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover26.nif_roles
