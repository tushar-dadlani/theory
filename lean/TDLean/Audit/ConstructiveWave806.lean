/-
  TDLean.Audit.ConstructiveWave806 -- axiom guards for: convexity closes a hole on the critical line: convexity on the right half of a disc centred on the line puts every zero of the disc on the line; convexity from three norm bounds (a criterion with a hypothesis; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHoleConv

/-! ### W806

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.conv_seg_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_seg_sign

/-- info: 'TDLean.Constructive.Cx.conv_seg_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_seg_mono

/-- info: 'TDLean.Constructive.Cx.seg_zero_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_zero_left

/-- info: 'TDLean.Constructive.Cx.seg_conv_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_conv_nozero

/-- info: 'TDLean.Constructive.Cx.seg_in_disc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_in_disc

/-- info: 'TDLean.Constructive.Cx.refl_in_disc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.refl_in_disc

/-- info: 'TDLean.Constructive.Cx.hole_conv_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hole_conv_line

/-- info: 'TDLean.Constructive.Cx.conv_of_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_of_bounds
