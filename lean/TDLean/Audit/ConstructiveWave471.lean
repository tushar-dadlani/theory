/-
  TDLean.Audit.ConstructiveWave471 -- axiom guards for: W471 (Hardy G7j): the grid search.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyGrid

/-! ### W471 (Hardy G7j): the grid search

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.dichQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.dichQ

/-- info: 'TDLean.Constructive.Cx.grid_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_cover

/-- info: 'TDLean.Constructive.Cx.grid_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_dec

/-- info: 'TDLean.Constructive.Cx.grid_xi' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.grid_xi

