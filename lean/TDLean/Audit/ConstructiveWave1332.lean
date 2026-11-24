/-
  TDLean.Audit.ConstructiveWave1332 -- axiom guards for: W1332: partial-sum approximation and polynomial growth in the strip (lch_approx, lch_grow); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLchGrow

/-! ### W1332: partial-sum approximation and polynomial growth in the strip (lch_approx, lch_grow); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.delT_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delT_sharp

/-- info: 'TDLean.Constructive.Cx.lch_tele_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_tele_sum

/-- info: 'TDLean.Constructive.Cx.lch_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_tail

/-- info: 'TDLean.Constructive.Cx.lch_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_approx

/-- info: 'TDLean.Constructive.Cx.delT_le4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.delT_le4

/-- info: 'TDLean.Constructive.Cx.lch_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_grow

