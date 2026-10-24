/-
  TDLean.Audit.ConstructiveWave343 -- axiom guards for: Constructive ladder -- W343: EF11b, the digamma recurrence.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDigammaRec

/-! ### Constructive ladder -- W343: EF11b, the digamma recurrence

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.psi_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_succ

/-- info: 'TDLean.Constructive.Cx.GamD_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GamD_succ

/-- info: 'TDLean.Constructive.Cx.deriv_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_agree
