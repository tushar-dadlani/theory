/-
  TDLean.Audit.ConstructiveWave906 -- axiom guards for: the digamma term enclosed unconditionally (wPsi_in'); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiInU

/-! ### W906

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wPsi_in'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsi_in'
