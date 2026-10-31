/-
  TDLean.Audit.ConstructiveWave631 -- axiom guards for: two facts about the Stirling logarithm (W631).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLxiFacts

/-! ### two facts about the Stirling logarithm (W631)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Lxi_real_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxi_real_im

/-- info: 'TDLean.Constructive.Cx.Lxi_rot_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lxi_rot_im

