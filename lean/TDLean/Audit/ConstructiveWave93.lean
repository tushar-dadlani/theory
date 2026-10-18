/-
  TDLean.Audit.ConstructiveWave93 -- axiom guards for: Constructive ladder --
  a calculus of bounded holomorphic functions on a set.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHoloCalc

/-! ### Constructive ladder -- HoloOn closed under restriction, equality, +, -, *, 1/F

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.holo_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_mono

/-- info: 'TDLean.Constructive.Cx.holo_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_congr

/-- info: 'TDLean.Constructive.Cx.holo_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_const

/-- info: 'TDLean.Constructive.Cx.holo_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_id

/-- info: 'TDLean.Constructive.Cx.holo_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_add

/-- info: 'TDLean.Constructive.Cx.holo_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_neg

/-- info: 'TDLean.Constructive.Cx.holo_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_mul

/-- info: 'TDLean.Constructive.Cx.holo_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_inv
