/-
  TDLean.Audit.ConstructiveWave395 -- axiom guards for: Constructive ladder -- W395: zeta'/zeta << log T on the cover (t(T) = O(log T)).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaBits

/-! ### Constructive ladder -- W395: zeta'/zeta << log T on the cover (t(T) = O(log T))

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.stepK_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stepK_bits

/-- info: 'TDLean.Constructive.Cx.iterK_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iterK_bits

/-- info: 'TDLean.Constructive.Cx.Az_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Az_bits

/-- info: 'TDLean.Constructive.Cx.tT_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tT_log

/-- info: 'TDLean.Constructive.Cx.zeta_ld_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_ld_log

