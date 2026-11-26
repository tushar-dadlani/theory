/-
  TDLean.Audit.ConstructiveWave1390 -- axiom guards for: W1390: the explicit formula in contour form, with no zero list.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl22

/-! ### W1390: the explicit formula in contour form, with no zero list

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.expl_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_cont

/-- info: 'TDLean.Constructive.Cx.expl_contO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_contO

/-- info: 'TDLean.Constructive.Cx.expl_contG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_contG

/-- info: 'TDLean.Constructive.Cx.expl_contGO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_contGO

