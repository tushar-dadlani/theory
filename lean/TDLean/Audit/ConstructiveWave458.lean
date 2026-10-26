/-
  TDLean.Audit.ConstructiveWave458 -- axiom guards for: W458 (Hardy G6e): delta near i.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTrigSmall

/-! ### W458 (Hardy G6e): delta near i

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.abs_sin_le_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_sin_le_abs

/-- info: 'TDLean.Constructive.R.cos_ge_quad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_ge_quad

/-- info: 'TDLean.Constructive.R.exp_sub_one_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_sub_one_abs

/-- info: 'TDLean.Constructive.R.cos_piHalf_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_piHalf_sub

/-- info: 'TDLean.Constructive.Cx.delta_est' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delta_est

