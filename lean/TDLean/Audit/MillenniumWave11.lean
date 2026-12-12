/-
  TDLean.Audit.MillenniumWave11 -- axiom guards for: Millennium -- wave 11 (Coq millennium-problems/ ported).

  Part of the roll-call registered in TDLean.lean (see TDLean/Audit.lean's header); a separate
  module so that adding it does not re-elaborate the existing guards. Every headline sits at tier
  L1 or below (`[propext, Classical.choice, Quot.sound]` or a subset); none uses `sorryAx`.
-/
import TDLean.Millennium.OctonionTable
import TDLean.Millennium.TriadicMetric
import TDLean.Millennium.PoincareGodel
import TDLean.Millennium.TowerCollapse
import TDLean.Millennium.Bogomolny
import TDLean.Millennium.CriticalLine
import TDLean.Millennium.CoqHyps

/-! ### Millennium -- wave 11 (Coq millennium-problems/ ported)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.OctonionTable.oct_non_associative_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.oct_non_associative_false

/-- info: 'TDLean.Millennium.OctonionTable.genuine_non_assoc' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.genuine_non_assoc

/-- info: 'TDLean.Millennium.OctonionTable.octMulRocq_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.octMulRocq_comm

/-- info: 'TDLean.Millennium.OctonionTable.octMulRocq_e1e4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.octMulRocq_e1e4

/-- info: 'TDLean.Millennium.OctonionTable.octMul_basis_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.octMul_basis_sq

/-- info: 'TDLean.Millennium.OctonionTable.octMul_anticomm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.octMul_anticomm

/-- info: 'TDLean.Millennium.OctonionTable.octMul_nonassoc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.octMul_nonassoc

/-- info: 'TDLean.Millennium.OctonionTable.rocq_orientation_zero_divisor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.rocq_orientation_zero_divisor

/-- info: 'TDLean.Millennium.OctonionTable.octMul_no_zero_divisor_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.OctonionTable.octMul_no_zero_divisor_witness

/-- info: 'TDLean.Millennium.TriadicMetric.phase_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TriadicMetric.phase_mul

/-- info: 'TDLean.Millennium.TriadicMetric.i_metric_i_phase_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TriadicMetric.i_metric_i_phase_false

/-- info: 'TDLean.Millennium.TriadicMetric.n_metric_i_phase_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TriadicMetric.n_metric_i_phase_false

/-- info: 'TDLean.Millennium.TriadicMetric.both_layers_same_metric_phase_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TriadicMetric.both_layers_same_metric_phase_false

/-- info: 'TDLean.Millennium.TriadicMetric.metric_phase_I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TriadicMetric.metric_phase_I

/-- info: 'TDLean.Millennium.TriadicMetric.cross_layer_via_omega_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TriadicMetric.cross_layer_via_omega_false

/-- info: 'TDLean.Millennium.PoincareGodel.perelman_and_unprovability_inconsistent' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PoincareGodel.perelman_and_unprovability_inconsistent

/-- info: 'TDLean.Millennium.PoincareGodel.expDecay_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PoincareGodel.expDecay_monotone

/-- info: 'TDLean.Millennium.PoincareGodel.expDecay_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PoincareGodel.expDecay_min

/-- info: 'TDLean.Millennium.PoincareGodel.expDecay_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PoincareGodel.expDecay_converges

/-- info: 'TDLean.Millennium.PoincareGodel.expDecay_not_solvable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PoincareGodel.expDecay_not_solvable

/-- info: 'TDLean.Millennium.PoincareGodel.template_from_poincare_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PoincareGodel.template_from_poincare_false

/-- info: 'TDLean.Millennium.PoincareGodel.template_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.PoincareGodel.template_finite

/-- info: 'TDLean.Millennium.TowerCollapse.step_kernel_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TowerCollapse.step_kernel_empty

/-- info: 'TDLean.Millennium.TowerCollapse.tower_domain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TowerCollapse.tower_domain

/-- info: 'TDLean.Millennium.TowerCollapse.tower_kernel_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TowerCollapse.tower_kernel_empty

/-- info: 'TDLean.Millennium.TowerCollapse.limit_domain' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TowerCollapse.limit_domain

/-- info: 'TDLean.Millennium.TowerCollapse.rank_positive_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TowerCollapse.rank_positive_false

/-- info: 'TDLean.Millennium.TowerCollapse.cohomology_class_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TowerCollapse.cohomology_class_empty

/-- info: 'TDLean.Millennium.TowerCollapse.simply_connected_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.TowerCollapse.simply_connected_all

/-- info: 'TDLean.Millennium.Bogomolny.hstar_hstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.Bogomolny.hstar_hstar

/-- info: 'TDLean.Millennium.Bogomolny.inner_hstar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.Bogomolny.inner_hstar

/-- info: 'TDLean.Millennium.Bogomolny.sum_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.Bogomolny.sum_sq

/-- info: 'TDLean.Millennium.Bogomolny.bogomolny' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.Bogomolny.bogomolny

/-- info: 'TDLean.Millennium.Bogomolny.bogomolny_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.Bogomolny.bogomolny_eq

/-- info: 'TDLean.Millennium.CriticalLine.critical_line_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CriticalLine.critical_line_fixed

/-- info: 'TDLean.Millennium.CriticalLine.hilbert_polya_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CriticalLine.hilbert_polya_line

/-- info: 'TDLean.Millennium.CriticalLine.rh_of_hilbertPolya' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CriticalLine.rh_of_hilbertPolya

/-- info: 'TDLean.Millennium.CoqHyps.kolmogorov_vacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqHyps.kolmogorov_vacuous

/-- info: 'TDLean.Millennium.CoqHyps.nth_prime_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqHyps.nth_prime_facts

/-- info: 'TDLean.Millennium.CoqHyps.prime_factorization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.CoqHyps.prime_factorization
