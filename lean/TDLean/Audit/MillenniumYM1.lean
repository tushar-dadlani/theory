/-
  TDLean.Audit.MillenniumYM1 -- axiom guards for: YM-1, ℤ/2 lattice gauge theory on a finite
  periodic lattice, choice-free (`Millennium/YMLattice*.lean`).

  Gauge invariance, reflection positivity (Osterwalder–Seiler) for all lattice sizes, the
  transfer-matrix formula for every period, exact spectra on small rings, and the exact solution
  of `ℤ/2N × ℤ/2` with exponential decay of Wilson-loop correlations. None uses
  `Classical.choice`.
-/
import TDLean.Millennium.YMLatticeExact

/-! ### YM-1: finite lattice gauge theory, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.YangMills.Lattice.rp_abstract' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.rp_abstract

/-- info: 'TDLean.Millennium.YangMills.Lattice.bsum_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.bsum_app

/-- info: 'TDLean.Millennium.YangMills.Lattice.bsum_split3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.bsum_split3

/-- info: 'TDLean.Millennium.YangMills.Lattice.plqT_gauge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.plqT_gauge

/-- info: 'TDLean.Millennium.YangMills.Lattice.plqS_gauge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.plqS_gauge

/-- info: 'TDLean.Millennium.YangMills.Lattice.weight_gauge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.weight_gauge

/-- info: 'TDLean.Millennium.YangMills.Lattice.weight_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.weight_nonneg

/-- info: 'TDLean.Millennium.YangMills.Lattice.weight_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.weight_factor

/-- info: 'TDLean.Millennium.YangMills.Lattice.idx_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.idx_inj

/-- info: 'TDLean.Millennium.YangMills.Lattice.idx_surj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.idx_surj

/-- info: 'TDLean.Millennium.YangMills.Lattice.idx_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.idx_lt

/-- info: 'TDLean.Millennium.YangMills.Lattice.cfg_sw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.cfg_sw

/-- info: 'TDLean.Millennium.YangMills.Lattice.reflection_positivity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.reflection_positivity

/-- info: 'TDLean.Millennium.YangMills.Lattice.rp_expectation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.rp_expectation

/-- info: 'TDLean.Millennium.YangMills.Lattice.Z_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.Z_pos

/-- info: 'TDLean.Millennium.YangMills.Lattice.torus2_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.torus2_closed

/-- info: 'TDLean.Millennium.YangMills.Lattice.ring_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.ring_closed

/-- info: 'TDLean.Millennium.YangMills.Lattice.rp_ring' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.rp_ring

/-- info: 'TDLean.Millennium.YangMills.Lattice.rp_torus2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.rp_torus2

/-- info: 'TDLean.Millennium.YangMills.Lattice.weight_gauge_torus2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.weight_gauge_torus2

/-- info: 'TDLean.Millennium.YangMills.Lattice.tK_symm' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.tK_symm

/-- info: 'TDLean.Millennium.YangMills.Lattice.tK_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.tK_nonneg

/-- info: 'TDLean.Millennium.YangMills.Lattice.dD_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.dD_nonneg

/-- info: 'TDLean.Millennium.YangMills.Lattice.Z_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.Z_two

/-- info: 'TDLean.Millennium.YangMills.Lattice.ring2_spectrum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.ring2_spectrum

/-- info: 'TDLean.Millennium.YangMills.Lattice.ring2_walsh_orth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.ring2_walsh_orth

/-- info: 'TDLean.Millennium.YangMills.Lattice.ring2_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.ring2_gap

/-- info: 'TDLean.Millennium.YangMills.Lattice.ring3_spectrum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.ring3_spectrum

/-- info: 'TDLean.Millennium.YangMills.Lattice.bsum_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.bsum_blocks

/-- info: 'TDLean.Millennium.YangMills.Lattice.chain_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.chain_sum

/-- info: 'TDLean.Millennium.YangMills.Lattice.amp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.amp_eq

/-- info: 'TDLean.Millennium.YangMills.Lattice.expNum_plane' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.expNum_plane

/-- info: 'TDLean.Millennium.YangMills.Lattice.Z_slices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.Z_slices

/-- info: 'TDLean.Millennium.YangMills.Lattice.tK_ring2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.tK_ring2

/-- info: 'TDLean.Millennium.YangMills.Lattice.path_ring2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.path_ring2

/-- info: 'TDLean.Millennium.YangMills.Lattice.Z_ring2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.Z_ring2

/-- info: 'TDLean.Millennium.YangMills.Lattice.wilson_ring2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.wilson_ring2

/-- info: 'TDLean.Millennium.YangMills.Lattice.wilson_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.wilson_decay

/-- info: 'TDLean.Millennium.YangMills.Lattice.wilson_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.wilson_lower

/-- info: 'TDLean.Millennium.YangMills.Lattice.wilson_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.YangMills.Lattice.wilson_pos
