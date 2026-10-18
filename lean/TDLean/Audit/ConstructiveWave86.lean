/-
  TDLean.Audit.ConstructiveWave86 -- axiom guards for: Constructive ladder --
  sum, product and inverse rules for derivatives on a set.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDerivRulesD

/-! ### Constructive ladder -- `(F+G)'`, `(−F)'`, `(FG)' = F'G + FG'`, `(1/F)' = −F'/F²` on a set

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.inv_rem_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_rem_alg

/-- info: 'TDLean.Constructive.Cx.addD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.addD

/-- info: 'TDLean.Constructive.Cx.negD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negD

/-- info: 'TDLean.Constructive.Cx.diff_le_of_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.diff_le_of_rem

/-- info: 'TDLean.Constructive.Cx.mulD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulD

/-- info: 'TDLean.Constructive.Cx.inv_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_core

/-- info: 'TDLean.Constructive.Cx.invD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invD
