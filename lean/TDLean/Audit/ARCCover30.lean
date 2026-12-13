/-
  TDLean.Audit.ARCCover30 -- axiom guards for TDLean.ARC.CoqCover30
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover30

/-- info: 'TDLean.ARC.CoqCover30.nat_to_color_total_round_trip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.nat_to_color_total_round_trip

/-- info: 'TDLean.ARC.CoqCover30.deserialize_serialize_row_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.deserialize_serialize_row_grid

/-- info: 'TDLean.ARC.CoqCover30.image_of_sigma_closed_under_round_trip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.image_of_sigma_closed_under_round_trip

/-- info: 'TDLean.ARC.CoqCover30.compose_laws' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.compose_laws

/-- info: 'TDLean.ARC.CoqCover30.identity_preserves_image' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.identity_preserves_image

/-- info: 'TDLean.ARC.CoqCover30.bind_functorial_on_preserving' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.bind_functorial_on_preserving

/-- info: 'TDLean.ARC.CoqCover30.bind_compose_pointwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.bind_compose_pointwise

/-- info: 'TDLean.ARC.CoqCover30.bind_solver_empty_demos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.bind_solver_empty_demos

/-- info: 'TDLean.ARC.CoqCover30.seven_symbol_arity_concrete' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.seven_symbol_arity_concrete

/-- info: 'TDLean.ARC.CoqCover30.bind_round_trip_is_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.bind_round_trip_is_identity

/-- info: 'TDLean.ARC.CoqCover30.bind_demos_independent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.bind_demos_independent

/-- info: 'TDLean.ARC.CoqCover30.flip_h_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.flip_h_twice

/-- info: 'TDLean.ARC.CoqCover30.bind_flip_h_compose_flip_v_concrete' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover30.bind_flip_h_compose_flip_v_concrete
