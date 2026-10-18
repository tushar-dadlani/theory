/-
  TDLean.Audit.ConstructiveWave113 -- axiom guards for: Constructive ladder --
  the estimate of Newman's contour integral.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanBound

/-! ### Constructive ladder -- the estimate of Newman's contour integral

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rint_sides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_sides

/-- info: 'TDLean.Constructive.Cx.mid_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mid_zero

/-- info: 'TDLean.Constructive.Cx.asm_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.asm_alg

/-- info: 'TDLean.Constructive.Cx.norm9_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm9_le

/-- info: 'TDLean.Constructive.Cx.newman_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.newman_bound
