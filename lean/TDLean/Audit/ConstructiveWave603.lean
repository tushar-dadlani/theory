/-
  TDLean.Audit.ConstructiveWave603 -- axiom guards for: The minimum modulus of a polynomial with no roots inside a rectangle (W603).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMinModPoly

/-! ### The minimum modulus of a polynomial with no roots inside a rectangle (W603)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pos_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pos_gap

/-- info: 'TDLean.Constructive.Cx.rgap_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgap_lo

/-- info: 'TDLean.Constructive.Cx.rgap_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgap_hi

/-- info: 'TDLean.Constructive.Cx.out_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.out_low

/-- info: 'TDLean.Constructive.Cx.out_low_list' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.out_low_list

/-- info: 'TDLean.Constructive.Cx.prodLin_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodLin_low

/-- info: 'TDLean.Constructive.Cx.norm_low_of_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_low_of_nsq

/-- info: 'TDLean.Constructive.Cx.pscale_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pscale_low

/-- info: 'TDLean.Constructive.Cx.R.inv_low_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.inv_low_of

/-- info: 'TDLean.Constructive.Cx.sz_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sz_le4

/-- info: 'TDLean.Constructive.Cx.poly_minmod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_minmod

