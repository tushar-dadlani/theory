/-
  TDLean.Audit.ConstructiveWave494 -- axiom guards for: P1 (Selberg): Gaussian mean-value inequality at equally spaced nodes.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPlanch5

/-! ### P1 (Selberg): Gaussian mean-value inequality at equally spaced nodes

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.aY_spaced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aY_spaced

/-- info: 'TDLean.Constructive.Cx.gker_spaced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gker_spaced

/-- info: 'TDLean.Constructive.Cx.gmvt_spaced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gmvt_spaced

