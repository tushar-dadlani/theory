/-
  TDLean.Audit.ConstructiveWave454 -- axiom guards for: W454 (Hardy G6a): the Fubini integrand.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyFG

/-! ### W454 (Hardy G6a): the Fubini integrand

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HT_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_ucs

/-- info: 'TDLean.Constructive.Cx.uc2_FG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc2_FG

