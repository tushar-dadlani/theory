/-
  TDLean.Audit.CategoryCover1 -- axiom guards for `TDLean.Category.CoqCover1`
  (phase 2: unnamed Coq results of `category-topos/`). Tier L1.
-/
import TDLean.Category.CoqCover1

/-- info: 'TDLean.Category.CoqCover1.tri_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.tri_table

/-- info: 'TDLean.Category.CoqCover1.diagonal_hits_bottom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.diagonal_hits_bottom

/-- info: 'TDLean.Category.CoqCover1.tri_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.tri_sign

/-- info: 'TDLean.Category.CoqCover1.comp7_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.comp7_table

/-- info: 'TDLean.Category.CoqCover1.mor_facts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.mor_facts

/-- info: 'TDLean.Category.CoqCover1.SELF_REFERENTIAL_TOPOS_ALGEBRA_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.SELF_REFERENTIAL_TOPOS_ALGEBRA_false

/-- info: 'TDLean.Category.CoqCover1.omega_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.omega_ext

/-- info: 'TDLean.Category.CoqCover1.heyting_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.heyting_table

/-- info: 'TDLean.Category.CoqCover1.heyting_eq_tri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.heyting_eq_tri

/-- info: 'TDLean.Category.CoqCover1.heyting_not_lattice_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.heyting_not_lattice_op

/-- info: 'TDLean.Category.CoqCover1.cantor_no_surjection' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.cantor_no_surjection

/-- info: 'TDLean.Category.CoqCover1.lawvere' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.lawvere

/-- info: 'TDLean.Category.CoqCover1.negation_no_fixedpoint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.CoqCover1.negation_no_fixedpoint

