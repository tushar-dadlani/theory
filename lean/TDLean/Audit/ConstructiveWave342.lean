/-
  TDLean.Audit.ConstructiveWave342 -- axiom guards for: Constructive ladder -- W342: EF11a, the test function decays like 1/|Im s|^2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFDecay

/-! ### Constructive ladder -- W342: EF11a, the test function decays like 1/|Im s|^2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gm_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gm_decay

/-- info: 'TDLean.Constructive.Cx.kern_bd_farM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_bd_farM
