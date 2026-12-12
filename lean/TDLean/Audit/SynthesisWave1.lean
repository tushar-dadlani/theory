/-
  TDLean.Audit.SynthesisWave1 -- axiom guards for: Synthesis -- wave 1 (06-synthesis: the tower and the honest cores).

  Part of the roll-call (see TDLean/Audit.lean's header); a separate module so that
  adding it does not re-elaborate the existing guards. Every headline is at tier L1
  or below.
-/
import TDLean.Synthesis.Tower
import TDLean.Synthesis.Cores

/-! ### Synthesis -- wave 1 (06-synthesis: the tower and the honest cores)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Synthesis.Tower.KSystem.step_domain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.KSystem.step_domain

/-- info: 'TDLean.Synthesis.Tower.KSystem.step_kernel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.KSystem.step_kernel

/-- info: 'TDLean.Synthesis.Tower.KSystem.tower_domain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.KSystem.tower_domain

/-- info: 'TDLean.Synthesis.Tower.KSystem.tower_kernel_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.KSystem.tower_kernel_succ

/-- info: 'TDLean.Synthesis.Tower.KSystem.tower_succ_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.KSystem.tower_succ_eq

/-- info: 'TDLean.Synthesis.Tower.KSystem.limit_domain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.KSystem.limit_domain

/-- info: 'TDLean.Synthesis.Tower.KSystem.perelman_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.KSystem.perelman_iff

/-- info: 'TDLean.Synthesis.Tower.Icc_diff_Ioc_zero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.Icc_diff_Ioc_zero

/-- info: 'TDLean.Synthesis.Tower.vanishing_point_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.vanishing_point_unique

/-- info: 'TDLean.Synthesis.Tower.insert_Ioc_eq_Icc_iff' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.insert_Ioc_eq_Icc_iff

/-- info: 'TDLean.Synthesis.Tower.observer_exists_unique' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.observer_exists_unique

/-- info: 'TDLean.Synthesis.Tower.cannot_self_observe_kernel_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.cannot_self_observe_kernel_false

/-- info: 'TDLean.Synthesis.Tower.solved_iff_identity_false' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Tower.solved_iff_identity_false

/-- info: 'TDLean.Synthesis.Cores.separates_iff_not_divides' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.separates_iff_not_divides

/-- info: 'TDLean.Synthesis.Cores.separates_of_lt' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.separates_of_lt

/-- info: 'TDLean.Synthesis.Cores.exists_prime_separating' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.exists_prime_separating

/-- info: 'TDLean.Synthesis.Cores.fGap_pos' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.fGap_pos

/-- info: 'TDLean.Synthesis.Cores.fGap_strictAnti' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.fGap_strictAnti

/-- info: 'TDLean.Synthesis.Cores.fGap_tendsto' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.fGap_tendsto

/-- info: 'TDLean.Synthesis.Cores.fGap_lt_third_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.fGap_lt_third_iff

/-- info: 'TDLean.Synthesis.Cores.walk_add_two' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.walk_add_two

/-- info: 'TDLean.Synthesis.Cores.attractor_walk_N_resolves_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.attractor_walk_N_resolves_false

/-- info: 'TDLean.Synthesis.Cores.attractor_walk_I_stable_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.attractor_walk_I_stable_false

/-- info: 'TDLean.Synthesis.Cores.walk_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.walk_eq

/-- info: 'TDLean.Synthesis.Cores.theLaw_eq_nor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.theLaw_eq_nor

/-- info: 'TDLean.Synthesis.Cores.swap_preserves_law_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.swap_preserves_law_false

/-- info: 'TDLean.Synthesis.Cores.swap_nor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.swap_nor

/-- info: 'TDLean.Synthesis.Cores.theLaw_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.theLaw_self

/-- info: 'TDLean.Synthesis.Cores.metric_triangle_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.metric_triangle_false

/-- info: 'TDLean.Synthesis.Cores.metric_eq_zero_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.metric_eq_zero_iff

/-- info: 'TDLean.Synthesis.Cores.sOR_eq_sXOR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.sOR_eq_sXOR

/-- info: 'TDLean.Synthesis.Cores.sOR_I_I' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.sOR_I_I

/-- info: 'TDLean.Synthesis.Cores.tintAdd_not_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.tintAdd_not_assoc

/-- info: 'TDLean.Synthesis.Cores.tZero_absorbing' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.tZero_absorbing

/-- info: 'TDLean.Synthesis.Cores.Interp.map_op' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.Interp.map_op

/-- info: 'TDLean.Synthesis.Cores.affine_involutive' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.affine_involutive

/-- info: 'TDLean.Synthesis.Cores.affine_fixed_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.affine_fixed_iff

/-- info: 'TDLean.Synthesis.Cores.affine_semiconj' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.affine_semiconj

/-- info: 'TDLean.Synthesis.Cores.reflect_re_eq_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.reflect_re_eq_iff

/-- info: 'TDLean.Synthesis.Cores.correction_decreases_error_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.correction_decreases_error_false

/-- info: 'TDLean.Synthesis.Cores.strict_descent_reaches_zero' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Synthesis.Cores.strict_descent_reaches_zero
