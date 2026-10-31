/-
  TDLean.Audit.ConstructiveWave637 -- axiom guards for: the weighted right side with edge-local lower bounds, and the bound of W (W637).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRgtWeightL

/-! ### the weighted right side with edge-local lower bounds, and the bound of W (W637)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.vp_clamp_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vp_clamp_eqv

/-- info: 'TDLean.Constructive.Cx.rgt_int_subL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgt_int_subL

/-- info: 'TDLean.Constructive.Cx.rgt_weighted_bdL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rgt_weighted_bdL

/-- info: 'TDLean.Constructive.Cx.w_lin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w_lin_alg

/-- info: 'TDLean.Constructive.Cx.w_diff_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w_diff_bd
