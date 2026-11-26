/-
  TDLean.Audit.ConstructiveWave1389 -- axiom guards for: W1389: the explicit formula with the Gaussian test function.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl21

/-! ### W1389: the explicit formula with the Gaussian test function

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gauE4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauE4

/-- info: 'TDLean.Constructive.Cx.gauE34' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauE34

/-- info: 'TDLean.Constructive.Cx.expl_gau' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_gau

/-- info: 'TDLean.Constructive.Cx.expl_gauO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expl_gauO

