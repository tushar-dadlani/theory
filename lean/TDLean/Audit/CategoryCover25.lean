/-
  TDLean.Audit.CategoryCover25 -- axiom guards for `TDLean.Category.CoqCover25`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover25

/-- info: 'TDLean.Category.CoqCover25.axis_from_diagonal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover25.axis_from_diagonal

/-- info: 'TDLean.Category.CoqCover25.parallel_type_deriver' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover25.parallel_type_deriver
