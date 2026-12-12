/-
  TDLean.Audit.SymbolsWave2 -- axiom guards for: Symbol ladder -- wave 2 (`05-higher-symbols/`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Symbols.HigherTables
import TDLean.Symbols.HigherCounts
import TDLean.Symbols.TheoryTower

/-! ### Symbol ladder -- wave 2 (`05-higher-symbols/`)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.HigherTables.compose5_facts' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.compose5_facts

/-- info: 'TDLean.Symbols.HigherTables.L5_missing_F_out_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.L5_missing_F_out_false

/-- info: 'TDLean.Symbols.HigherTables.two_sided_zero_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.two_sided_zero_unique

/-- info: 'TDLean.Symbols.HigherTables.three_element_monoids' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.three_element_monoids

/-- info: 'TDLean.Symbols.HigherTables.gForward_eq_tbl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.gForward_eq_tbl

/-- info: 'TDLean.Symbols.HigherTables.embed5to7_not_hom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.embed5to7_not_hom

/-- info: 'TDLean.Symbols.HigherTables.l5_to_l7_not_hom' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.l5_to_l7_not_hom

/-- info: 'TDLean.Symbols.HigherTables.sum_image_involution' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.sum_image_involution

/-- info: 'TDLean.Symbols.HigherTables.energy_balanced' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.energy_balanced

/-- info: 'TDLean.Symbols.HigherTables.diag7_not_equivariant' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.diag7_not_equivariant

/-- info: 'TDLean.Symbols.HigherTables.pyramid_lines_not_fano' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.pyramid_lines_not_fano

/-- info: 'TDLean.Symbols.HigherTables.faceMap_involution' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.faceMap_involution

/-- info: 'TDLean.Symbols.HigherTables.gaussian_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherTables.gaussian_swap

/-- info: 'TDLean.Symbols.HigherCounts.simStep_iterate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.simStep_iterate

/-- info: 'TDLean.Symbols.HigherCounts.banner_live_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.banner_live_false

/-- info: 'TDLean.Symbols.HigherCounts.base_dist_fibres' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.base_dist_fibres

/-- info: 'TDLean.Symbols.HigherCounts.sqrt2_convergent_3_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.sqrt2_convergent_3_false

/-- info: 'TDLean.Symbols.HigherCounts.sqrt2_pell' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.sqrt2_pell

/-- info: 'TDLean.Symbols.HigherCounts.euclidGcd_eq_gcd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.euclidGcd_eq_gcd

/-- info: 'TDLean.Symbols.HigherCounts.hopf_uniqueness_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.hopf_uniqueness_false

/-- info: 'TDLean.Symbols.HigherCounts.uniqueness_of_hopf_coord_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.uniqueness_of_hopf_coord_false

/-- info: 'TDLean.Symbols.HigherCounts.founding_axioms_inconsistent' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.founding_axioms_inconsistent

/-- info: 'TDLean.Symbols.HigherCounts.axis_equiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.axis_equiv

/-- info: 'TDLean.Symbols.HigherCounts.div45_identity' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.div45_identity

/-- info: 'TDLean.Symbols.HigherCounts.leafSum_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.leafSum_four

/-- info: 'TDLean.Symbols.HigherCounts.leafSum_mod_three' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.leafSum_mod_three

/-- info: 'TDLean.Symbols.HigherCounts.rot_id_not_unit' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.rot_id_not_unit

/-- info: 'TDLean.Symbols.HigherCounts.second_difference' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.HigherCounts.second_difference

/-- info: 'TDLean.Symbols.TheoryTower.extension_extends' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.TheoryTower.extension_extends

/-- info: 'TDLean.Symbols.TheoryTower.extension_complete' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.TheoryTower.extension_complete

/-- info: 'TDLean.Symbols.TheoryTower.still_incomplete_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.TheoryTower.still_incomplete_false

/-- info: 'TDLean.Symbols.TheoryTower.depthLt_strict_total' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.TheoryTower.depthLt_strict_total

/-- info: 'TDLean.Symbols.TheoryTower.functor_faithful_vacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.TheoryTower.functor_faithful_vacuous

/-- info: 'TDLean.Symbols.TheoryTower.embedding_respects_depth_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.TheoryTower.embedding_respects_depth_false

/-- info: 'TDLean.Symbols.TheoryTower.substrate_capacity_empty' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.TheoryTower.substrate_capacity_empty
