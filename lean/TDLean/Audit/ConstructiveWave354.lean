/-
  TDLean.Audit.ConstructiveWave354 -- axiom guards for: Constructive ladder -- W354: EF11m, G'/G along the whole top line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFTopLine

/-! ### Constructive ladder -- W354: EF11m, G'/G along the whole top line

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.top_line_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_line_logd

/-- info: 'TDLean.Constructive.Cx.landau_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.landau_core

/-- info: 'TDLean.Constructive.Cx.top_line_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_line_full
