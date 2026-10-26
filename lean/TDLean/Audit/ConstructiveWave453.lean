/-
  TDLean.Audit.ConstructiveWave453 -- axiom guards for: W453 (Hardy G5): Xi in kernel form.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyXi

/-! ### W453 (Hardy G5): Xi in kernel form

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ccH_inv_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ccH_inv_re

/-- info: 'TDLean.Constructive.Cx.xi_HlF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_HlF

