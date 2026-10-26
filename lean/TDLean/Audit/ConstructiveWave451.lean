/-
  TDLean.Audit.ConstructiveWave451 -- axiom guards for: W451 (Hardy G4): the kernel H on a strip box.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyH

/-! ### W451 (Hardy G4): the kernel H on a strip box

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HT_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_hasDeriv

/-- info: 'TDLean.Constructive.Cx.HT_decay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_decay

/-- info: 'TDLean.Constructive.Cx.HT_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_even

/-- info: 'TDLean.Constructive.Cx.HT_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_real

