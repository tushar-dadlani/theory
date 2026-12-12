/-
  TDLean.Audit.CategoryWave1 -- axiom guards for: Category and topos -- wave 1 (`category-topos/`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Category.Lawvere
import TDLean.Category.Cylindric
import TDLean.Category.FormalTower

/-! ### Category and topos -- wave 1 (`category-topos/`)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Category.Lawvere.lawvere_fixed_point' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.lawvere_fixed_point

/-- info: 'TDLean.Category.Lawvere.lawvere_no_surjection' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.lawvere_no_surjection

/-- info: 'TDLean.Category.Lawvere.not_ne_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.not_ne_self

/-- info: 'TDLean.Category.Lawvere.cantor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.cantor

/-- info: 'TDLean.Category.Lawvere.no_equiv_pred' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.no_equiv_pred

/-- info: 'TDLean.Category.Lawvere.compl_ne_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.compl_ne_self

/-- info: 'TDLean.Category.Lawvere.om_not_not_heyting' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.om_not_not_heyting

/-- info: 'TDLean.Category.Lawvere.ratPhase_seven' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.ratPhase_seven

/-- info: 'TDLean.Category.Lawvere.wheel_thirty' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.wheel_thirty

/-- info: 'TDLean.Category.Lawvere.meet_join_are_max' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.meet_join_are_max

/-- info: 'TDLean.Category.Lawvere.absorption_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.absorption_false

/-- info: 'TDLean.Category.Lawvere.bihom_count' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.bihom_count

/-- info: 'TDLean.Category.Lawvere.map_is_endo_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.map_is_endo_false

/-- info: 'TDLean.Category.Lawvere.fwd_bwd_cancel_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Lawvere.fwd_bwd_cancel_false

/-- info: 'TDLean.Category.Cylindric.cylindric_axioms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Cylindric.cylindric_axioms

/-- info: 'TDLean.Category.Cylindric.bexists_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Cylindric.bexists_iff

/-- info: 'TDLean.Category.Cylindric.bounded_C2_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Cylindric.bounded_C2_false

/-- info: 'TDLean.Category.Cylindric.transpose_swaps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Cylindric.transpose_swaps

/-- info: 'TDLean.Category.Cylindric.d4_compose_not_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Cylindric.d4_compose_not_assoc

/-- info: 'TDLean.Category.Cylindric.rot90_moves_diagonal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Cylindric.rot90_moves_diagonal

/-- info: 'TDLean.Category.Cylindric.pullback_c1_naturality' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Cylindric.pullback_c1_naturality

/-- info: 'TDLean.Category.Cylindric.bridge_completeness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.Cylindric.bridge_completeness

/-- info: 'TDLean.Category.FormalTower.godel_sentence_inconsistent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.godel_sentence_inconsistent

/-- info: 'TDLean.Category.FormalTower.coq_is_self_referential' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.coq_is_self_referential

/-- info: 'TDLean.Category.FormalTower.finite_kernel_halts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.finite_kernel_halts

/-- info: 'TDLean.Category.FormalTower.F_level_facts' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.F_level_facts

/-- info: 'TDLean.Category.FormalTower.limit_axioms_inconsistent' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.limit_axioms_inconsistent

/-- info: 'TDLean.Category.FormalTower.diff_laws_derivable' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.diff_laws_derivable

/-- info: 'TDLean.Category.FormalTower.sound_diffs_trivial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.sound_diffs_trivial

/-- info: 'TDLean.Category.FormalTower.tower_monotone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.tower_monotone

/-- info: 'TDLean.Category.FormalTower.confirmed_iff_explains_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.confirmed_iff_explains_false

/-- info: 'TDLean.Category.FormalTower.unanimous_agreement' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Category.FormalTower.unanimous_agreement
