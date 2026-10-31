/-
  TDLean.Audit.ConstructiveWave633 -- axiom guards for: the side split with side-local hypotheses (W633).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSideSplitL

/-! ### the side split with side-local hypotheses (W633)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sideUs_splitL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sideUs_splitL

