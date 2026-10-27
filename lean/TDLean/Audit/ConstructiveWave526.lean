/-
  TDLean.Audit.ConstructiveWave526 -- axiom guards for: The multiplier m_h (Selberg D26).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMh

/-! ### The multiplier m_h (Selberg D26)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mh_le_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mh_le_h

/-- info: 'TDLean.Constructive.Cx.mh_ftc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mh_ftc

/-- info: 'TDLean.Constructive.Cx.mh_le_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mh_le_x

/-- info: 'TDLean.Constructive.Cx.mulconj_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulconj_mul

/-- info: 'TDLean.Constructive.Cx.ksq_le_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ksq_le_h

/-- info: 'TDLean.Constructive.Cx.ksq_le_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ksq_le_x

