/-
  TDLean.Audit.ConstructiveWave460 -- axiom guards for: W460 (Hardy G6g): Delta through the integrals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyTrans

/-! ### W460 (Hardy G6g): Delta through the integrals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_dltN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_dltN

/-- info: 'TDLean.Constructive.Cx.uc2_FL_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc2_FL_u

/-- info: 'TDLean.Constructive.Cx.uc2_FR_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc2_FR_u

/-- info: 'TDLean.Constructive.Cx.dltL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltL

/-- info: 'TDLean.Constructive.Cx.dltR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dltR

