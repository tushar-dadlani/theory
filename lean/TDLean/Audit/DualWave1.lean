/-
  TDLean.Audit.DualWave1 -- axiom guards for: Dual boundary emergence -- phases A-C: torsion-free progressions have no finite invariant orbit; two-ended completion, its universal property, and the segment model.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Dual.Ends
import TDLean.Dual.Orbit
import TDLean.Dual.Segment

/-! ### Dual boundary emergence -- phases A-C: torsion-free progressions have no finite invariant orbit; two-ended completion, its universal property, and the segment model

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Dual.Grp.zpow_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.zpow_inj

/-- info: 'TDLean.Dual.Grp.pigeon' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.pigeon

/-- info: 'TDLean.Dual.Grp.no_finite_orbit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.no_finite_orbit

/-- info: 'TDLean.Dual.Grp.inv_fwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.inv_fwd

/-- info: 'TDLean.Dual.Grp.inv_bwd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.inv_bwd

/-- info: 'TDLean.Dual.Grp.inv_T' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.inv_T

/-- info: 'TDLean.Dual.Grp.inv_T_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.inv_T_comm

/-- info: 'TDLean.Dual.Grp.finite_orbit_of_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.finite_orbit_of_order

/-- info: 'TDLean.Dual.Grp.bool_not_inf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.bool_not_inf

/-- info: 'TDLean.Dual.Grp.mul_hom_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.mul_hom_one

/-- info: 'TDLean.Dual.Grp.left_mul_hom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.Grp.left_mul_hom

/-- info: 'TDLean.Dual.actual_of_nonclosure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.actual_of_nonclosure

/-- info: 'TDLean.Dual.nonclosure_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.nonclosure_empty

/-- info: 'TDLean.Dual.no_actual_empty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.no_actual_empty

/-- info: 'TDLean.Dual.nonclosure_of_inf_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.nonclosure_of_inf_order

/-- info: 'TDLean.Dual.ends_t2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ends_t2

/-- info: 'TDLean.Dual.ends1_t2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ends1_t2

/-- info: 'TDLean.Dual.bare_insufficient' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.bare_insufficient

/-- info: 'TDLean.Dual.ends_lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ends_lift

/-- info: 'TDLean.Dual.ends_lift_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.ends_lift_unique

/-- info: 'TDLean.Dual.no_map_E1_E2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.no_map_E1_E2

/-- info: 'TDLean.Dual.dual_forced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.dual_forced

/-- info: 'TDLean.Dual.order_separates' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.order_separates

/-- info: 'TDLean.Dual.seg_recip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.seg_recip

/-- info: 'TDLean.Dual.D_invol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.D_invol

/-- info: 'TDLean.Dual.D_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.D_zero

/-- info: 'TDLean.Dual.D_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.D_one

/-- info: 'TDLean.Dual.seg_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.seg_mono

/-- info: 'TDLean.Dual.seg_reflect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.seg_reflect

/-- info: 'TDLean.Dual.bwd_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.bwd_lim

/-- info: 'TDLean.Dual.fwd_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.fwd_lim

/-- info: 'TDLean.Dual.seg_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.seg_lo

/-- info: 'TDLean.Dual.seg_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.seg_hi

/-- info: 'TDLean.Dual.seg_D_i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.seg_D_i

/-- info: 'TDLean.Dual.D_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.D_cont

/-- info: 'TDLean.Dual.seg_lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Dual.seg_lift

