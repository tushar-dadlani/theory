/-
  TDLean.Audit.CxDistWave1 -- axiom guards for the distribution relations of the Gaussian class sums
  (`Cx.dist_t` at fixed `y`, `Cx.dist_lim` for the class limits) and their lattice-sum infrastructure
  (CxDist1..4) -- exactly `[propext, Quot.sound]`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDist4

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bzs_block' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_block

/-- info: 'TDLean.Constructive.Cx.bzs_sparse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_sparse

/-- info: 'TDLean.Constructive.Cx.bzs_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_esum

/-- info: 'TDLean.Constructive.Cx.bzs_negate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_negate

/-- info: 'TDLean.Constructive.Cx.pdg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pdg

/-- info: 'TDLean.Constructive.Cx.rot_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rot_sum

/-- info: 'TDLean.Constructive.Cx.coset_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coset_iff

/-- info: 'TDLean.Constructive.Cx.coset_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coset_count

/-- info: 'TDLean.Constructive.Cx.icl_ifc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.icl_ifc

/-- info: 'TDLean.Constructive.Cx.ClsG_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ClsG_lat

/-- info: 'TDLean.Constructive.Cx.gS_ifc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gS_ifc

/-- info: 'TDLean.Constructive.Cx.lab_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lab_iff

/-- info: 'TDLean.Constructive.Cx.rlab_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rlab_iff

/-- info: 'TDLean.Constructive.Cx.dvI_absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dvI_absorb

/-- info: 'TDLean.Constructive.Cx.wgt_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wgt_pi

/-- info: 'TDLean.Constructive.Cx.lhs_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lhs_pt

/-- info: 'TDLean.Constructive.Cx.dist_t' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dist_t

/-- info: 'TDLean.Constructive.Cx.esum_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_close

/-- info: 'TDLean.Constructive.Cx.clsG_lim_unif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clsG_lim_unif

/-- info: 'TDLean.Constructive.Cx.dist_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dist_lim
