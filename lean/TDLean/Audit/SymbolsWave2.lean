/-
  TDLean.Audit.SymbolsWave2 -- axiom guards for: Symbol ladder -- wave 2 (polygons, step-4 square, refutations).

  Part of the roll-call (see TDLean/Audit.lean's header); a separate module so that
  adding it does not re-elaborate the existing guards. Every headline is at tier L1
  or below.
-/
import TDLean.Symbols.Polygon
import TDLean.Symbols.Refutations
import TDLean.Symbols.Square

/-! ### Symbol ladder -- wave 2 (polygons, step-4 square, refutations)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.Polygon.perimeter_lt_two_pi' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Polygon.perimeter_lt_two_pi

/-- info: 'TDLean.Symbols.Polygon.n_sin_gt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Polygon.n_sin_gt

/-- info: 'TDLean.Symbols.Polygon.two_pi_sub_perimeter_lt' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Polygon.two_pi_sub_perimeter_lt

/-- info: 'TDLean.Symbols.Polygon.ngon_limit' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Polygon.ngon_limit

/-- info: 'TDLean.Symbols.Polygon.fermat_gap_bound_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Polygon.fermat_gap_bound_false

/-- info: 'TDLean.Symbols.Polygon.fermat_five_not_prime' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Polygon.fermat_five_not_prime

/-- info: 'TDLean.Symbols.Polygon.fermat_prime_of_le_four' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Polygon.fermat_prime_of_le_four

/-- info: 'TDLean.Symbols.Refutations.encodeRel_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.encodeRel_same

/-- info: 'TDLean.Symbols.Refutations.swap_preserves_encoding_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.swap_preserves_encoding_iff

/-- info: 'TDLean.Symbols.Refutations.different_encodes_to_integer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.different_encodes_to_integer

/-- info: 'TDLean.Symbols.Refutations.off_diag_moves_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.off_diag_moves_false

/-- info: 'TDLean.Symbols.Refutations.swap_fixed_iff_diag' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.swap_fixed_iff_diag

/-- info: 'TDLean.Symbols.Refutations.apex_transform_involution_false' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.apex_transform_involution_false

/-- info: 'TDLean.Symbols.Refutations.combined_always_xor_diag_false' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.combined_always_xor_diag_false

/-- info: 'TDLean.Symbols.Refutations.apex_mod_two' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.apex_mod_two

/-- info: 'TDLean.Symbols.Refutations.omega_is_universal_root_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.omega_is_universal_root_false

/-- info: 'TDLean.Symbols.Refutations.fano_map_involution_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.fano_map_involution_false

/-- info: 'TDLean.Symbols.Refutations.map_unique_agreement_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.map_unique_agreement_false

/-- info: 'TDLean.Symbols.Refutations.map_unique_agreement_bits' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.map_unique_agreement_bits

/-- info: 'TDLean.Symbols.Refutations.phase_mul_not_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.phase_mul_not_assoc

/-- info: 'TDLean.Symbols.Refutations.three_must_coexist_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.three_must_coexist_false

/-- info: 'TDLean.Symbols.Refutations.certCompose_not_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.certCompose_not_assoc

/-- info: 'TDLean.Symbols.Refutations.triadic_modus_ponens_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.triadic_modus_ponens_false

/-- info: 'TDLean.Symbols.Refutations.triadic_modus_ponens_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.triadic_modus_ponens_iff

/-- info: 'TDLean.Symbols.Refutations.F_is_top_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.F_is_top_false

/-- info: 'TDLean.Symbols.Refutations.tLe_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Refutations.tLe_total

/-- info: 'TDLean.Symbols.Square.cell_add_self' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Square.cell_add_self

/-- info: 'TDLean.Symbols.Square.cells_not_zmod4' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Square.cells_not_zmod4

/-- info: 'TDLean.Symbols.Square.rot_eq_swap_mod_two' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Square.rot_eq_swap_mod_two

/-- info: 'TDLean.Symbols.Square.two_eq_neg_I_mul_sq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Square.two_eq_neg_I_mul_sq

/-- info: 'TDLean.Symbols.Square.affine_part_bijective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Square.affine_part_bijective

/-- info: 'TDLean.Symbols.Square.line_at_infinity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Square.line_at_infinity

/-- info: 'TDLean.Symbols.Square.prism_fiber_card' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Square.prism_fiber_card
