/-
  TDLean.Audit.ConstructiveWave616 -- axiom guards for: The first moment of xi folded onto the right half (W616).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiHalf

/-! ### The first moment of xi folded onto the right half (W616)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.integral_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_half

/-- info: 'TDLean.Constructive.Cx.intI_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_im

/-- info: 'TDLean.Constructive.Cx.sideUs_xi_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUs_xi_even

/-- info: 'TDLean.Constructive.Cx.wXi_im_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wXi_im_even

/-- info: 'TDLean.Constructive.Cx.wind1_re_xi_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind1_re_xi_half

