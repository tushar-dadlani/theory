/-
  TDLean.Audit.ConstructiveWave22 -- axiom guards for: Constructive ladder -- the addition formulas.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.TrigAdd

/-! ### Constructive ladder -- `cos (x + y)`, `sin (x + y)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.re_add_w' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.re_add_w

/-- info: 'TDLean.Constructive.im_add_w' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.im_add_w

/-- info: 'TDLean.Constructive.add_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.add_tri

/-- info: 'TDLean.Constructive.add_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.add_rat

/-- info: 'TDLean.Constructive.cos_add_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cos_add_small

/-- info: 'TDLean.Constructive.sin_add_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.sin_add_small

/-- info: 'TDLean.Constructive.Series.neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Series.neg

/-- info: 'TDLean.Constructive.R.ofSeries_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofSeries_add

/-- info: 'TDLean.Constructive.R.cos_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_add

/-- info: 'TDLean.Constructive.R.sin_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sin_add
