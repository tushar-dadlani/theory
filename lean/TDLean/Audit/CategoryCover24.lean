/-
  TDLean.Audit.CategoryCover24 -- axiom guards for `TDLean.Category.CoqCover24`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover24

/-- info: 'TDLean.Category.CoqCover24.isPrime_of_prime' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover24.isPrime_of_prime

/-- info: 'TDLean.Category.CoqCover24.triadic_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover24.triadic_table
