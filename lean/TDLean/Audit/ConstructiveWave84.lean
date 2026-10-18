/-
  TDLean.Audit.ConstructiveWave84 -- axiom guards for: Constructive ladder --
  clamping into a box; holomorphic functions on a set made total.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxClamp

/-! ### Constructive ladder -- `clampQ`; `clampSq`;
`F(clamp s)` keeps the derivative on the inner disk

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.clampHi_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampHi_eqv

/-- info: 'TDLean.Constructive.R.clampHi_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampHi_respects

/-- info: 'TDLean.Constructive.R.clampQ_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampQ_lo

/-- info: 'TDLean.Constructive.R.clampQ_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampQ_hi

/-- info: 'TDLean.Constructive.R.clampQ_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampQ_eqv

/-- info: 'TDLean.Constructive.R.clampQ_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.clampQ_respects

/-- info: 'TDLean.Constructive.Cx.clampSq_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clampSq_respects

/-- info: 'TDLean.Constructive.Cx.q_lohi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_lohi

/-- info: 'TDLean.Constructive.Cx.box_coord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_coord

/-- info: 'TDLean.Constructive.Cx.clampSq_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clampSq_box

/-- info: 'TDLean.Constructive.Cx.coord_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coord_in

/-- info: 'TDLean.Constructive.Cx.clampSq_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.clampSq_eqv

/-- info: 'TDLean.Constructive.Cx.DB_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.DB_box

/-- info: 'TDLean.Constructive.Cx.tot_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tot_hasDeriv

/-- info: 'TDLean.Constructive.Cx.tot_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tot_respects
