/-
  TDLean.Audit.ConstructiveWave454a -- axiom guards for: W454a: joint uniform continuity.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxUC2

/-! ### W454a: joint uniform continuity

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uc2_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc2_mul

/-- info: 'TDLean.Constructive.Cx.uc2_phase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc2_phase

