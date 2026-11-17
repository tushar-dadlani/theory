/-
  TDLean.Audit.ConstructiveWave902 -- axiom guards for: the digamma term in closed form (wPsi_val); Move 10, stage D

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiVal

/-! ### W902

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wPsiR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiR

/-- info: 'TDLean.Constructive.Cx.wPsiR_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsiR_alg

/-- info: 'TDLean.Constructive.Cx.wPsi_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsi_val
