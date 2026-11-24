/-
  TDLean.Audit.ConstructiveWave1339 -- axiom guards for: W1339: regrouping a dominated series by residue classes (dLim_regroup); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRegroup

/-! ### W1339: regrouping a dominated series by residue classes (dLim_regroup); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbound_res' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbound_res

/-- info: 'TDLean.Constructive.Cx.esum_regroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_regroup

/-- info: 'TDLean.Constructive.Cx.esum_le_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_le_const

/-- info: 'TDLean.Constructive.Cx.dLim_regroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_regroup

