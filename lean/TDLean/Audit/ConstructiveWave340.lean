/-
  TDLean.Audit.ConstructiveWave340 -- axiom guards for: Constructive ladder -- W340: EF10i, the model of G and G' on the pigeonhole budget.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaModelL

/-! ### Constructive ladder -- W340: EF10i, the model of G and G' on the pigeonhole budget

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zmodelL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodelL

/-- info: 'TDLean.Constructive.Cx.model_DL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.model_DL

/-- info: 'TDLean.Constructive.Cx.deriv_ptL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_ptL
