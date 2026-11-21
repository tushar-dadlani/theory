/-
  TDLean.Audit.ConstructiveWave1123 -- axiom guards for: the one-parameter Weil criterion: RH ⇔ q(u) ≤ q(0) for all u ≥ 0 (qshift_rh, rh_iff_qshift); Move 16

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxQShiftW

/-! ### W1123

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qshift_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qshift_rh

/-- info: 'TDLean.Constructive.Cx.rh_iff_qshift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_qshift
