/-
  TDLean.Audit.ConstructiveWave497 -- axiom guards for: P3a (Selberg): shifting interval integrals by a real amount.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRShift

/-! ### P3a (Selberg): shifting interval integrals by a real amount

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_shiftQ_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_shiftQ_close

/-- info: 'TDLean.Constructive.Cx.intI_shiftR_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_shiftR_close

