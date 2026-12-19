/-
  TDLean.Audit.ConstructiveWave751 -- axiom guards for: the explicit modulus of the target and the verified prefix to n = 302 (W751).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHModulus308
import TDLean.Constructive.CxRHModulusGood

/-! ### W751

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Loc

/-- info: 'TDLean.Constructive.Cx.loc_of_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_of_rh

/-- info: 'TDLean.Constructive.Cx.rh_of_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_of_loc

/-- info: 'TDLean.Constructive.Cx.rh_iff_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_loc

/-- info: 'TDLean.Constructive.Cx.mod_xi_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mod_xi_low

/-- info: 'TDLean.Constructive.Cx.modC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.modC

/-- info: 'TDLean.Constructive.Cx.mod_caseC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mod_caseC

/-- info: 'TDLean.Constructive.Cx.mod_region' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mod_region

/-- info: 'TDLean.Constructive.Cx.loc_modulus_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.loc_modulus_gen

/-- info: 'TDLean.Constructive.Cx.mod_caseB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mod_caseB

/-- info: 'TDLean.Constructive.Cx.mod_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mod_band

/-- info: 'TDLean.Constructive.Cx.mod308_band' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mod308_band

/-- info: 'TDLean.Constructive.Cx.mod_prefix_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mod_prefix_gen

/-- info: 'TDLean.Constructive.Cx.rh_prefix_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_prefix_ext

/-- info: 'TDLean.Constructive.Cx.HData' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HData

/-- info: 'TDLean.Constructive.Cx.GoodHeights' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GoodHeights

/-- info: 'TDLean.Constructive.Cx.kexp_pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kexp_pass

/-- info: 'TDLean.Constructive.Cx.pi01_of_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pi01_of_online

/-- info: 'TDLean.Constructive.Cx.rh_of_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_of_good

/-- info: 'TDLean.Constructive.Cx.good_pi01' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.good_pi01
