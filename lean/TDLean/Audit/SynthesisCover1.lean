/-
  TDLean.Audit.SynthesisCover1 -- axiom guards for TDLean.Synthesis.CoqCover1 (phase-2 accounting of
  unnamed 06-synthesis results). Every headline is at tier L1 or below.
-/
import TDLean.Synthesis.CoqCover1

/-- info: 'TDLean.Synthesis.CoqCover1.observer_factorizes' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.observer_factorizes

/-- info: 'TDLean.Synthesis.CoqCover1.geoTower_stabilizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.geoTower_stabilizes

/-- info: 'TDLean.Synthesis.CoqCover1.strata_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.strata_table

/-- info: 'TDLean.Synthesis.CoqCover1.forward_collapse' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.forward_collapse

/-- info: 'TDLean.Synthesis.CoqCover1.gaugecirc_complement_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.gaugecirc_complement_gap

/-- info: 'TDLean.Synthesis.CoqCover1.no_stratum_in_open_zone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.no_stratum_in_open_zone

/-- info: 'TDLean.Synthesis.CoqCover1.observer_is_unique_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.observer_is_unique_minimum

/-- info: 'TDLean.Synthesis.CoqCover1.F_gap_always_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.F_gap_always_positive

/-- info: 'TDLean.Synthesis.CoqCover1.F_gap_matches_strata' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.F_gap_matches_strata

/-- info: 'TDLean.Synthesis.CoqCover1.F_gap_enters_empty_zone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.F_gap_enters_empty_zone

/-- info: 'TDLean.Synthesis.CoqCover1.F_gap_geometrically_unrealizable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.F_gap_geometrically_unrealizable

/-- info: 'TDLean.Synthesis.CoqCover1.triple_completeness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.triple_completeness

/-- info: 'TDLean.Synthesis.CoqCover1.L_triple_is_well_located' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.L_triple_is_well_located

/-- info: 'TDLean.Synthesis.CoqCover1.L_substrate_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.L_substrate_facts

/-- info: 'TDLean.Synthesis.CoqCover1.symbolicUniverse_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.symbolicUniverse_table

/-- info: 'TDLean.Synthesis.CoqCover1.tint_rays' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.tint_rays

/-- info: 'TDLean.Synthesis.CoqCover1.unary_ext' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.unary_ext

/-- info: 'TDLean.Synthesis.CoqCover1.sym3_eq_dec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.CoqCover1.sym3_eq_dec
