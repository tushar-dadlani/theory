/-
  TDLean.Audit.ConstructiveWave110 -- axiom guards for: Constructive ladder --
  the truncated integral left of Re s = 1.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTruncBound

/-! ### Constructive ladder -- the truncated integral left of `Re s = 1`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rpw_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpw_gap

/-- info: 'TDLean.Constructive.Cx.exp_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_between

/-- info: 'TDLean.Constructive.Cx.tint_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tint_left

/-- info: 'TDLean.Constructive.Cx.tI_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tI_left

/-- info: 'TDLean.Constructive.Cx.tsum_yb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_yb

/-- info: 'TDLean.Constructive.Cx.tsum_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_left
