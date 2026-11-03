/-
  TDLean.Audit.ConstructiveWave688 -- axiom guards for: the far factor with Blaschke factors for the near roots (W688).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBlaschkeLow

/-! ### `Cx.bl_factor`, `Cx.blP_prodL`, `Cx.prodL_ns_le`, `Cx.poly_low4B`, `Cx.poly_pt_exact4B` (W688)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.blI_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blI_length

/-- info: 'TDLean.Constructive.Cx.bl_factor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bl_factor

/-- info: 'TDLean.Constructive.Cx.blP_prodL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blP_prodL

/-- info: 'TDLean.Constructive.Cx.prodL_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodL_append

/-- info: 'TDLean.Constructive.Cx.norm_le_of_ns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_le_of_ns

/-- info: 'TDLean.Constructive.Cx.prodL_ns_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodL_ns_le

/-- info: 'TDLean.Constructive.Cx.norm_blI_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_blI_le

/-- info: 'TDLean.Constructive.Cx.two_ns_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_ns_le

/-- info: 'TDLean.Constructive.Cx.poly_low4B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_low4B

/-- info: 'TDLean.Constructive.Cx.filter_len_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.filter_len_add

/-- info: 'TDLean.Constructive.Cx.poly_pt_exact4B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_pt_exact4B
