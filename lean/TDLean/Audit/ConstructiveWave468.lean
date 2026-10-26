/-
  TDLean.Audit.ConstructiveWave468 -- axiom guards for: W468 (Hardy G7g): the weight bounds.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyW

/-! ### W468 (Hardy G7g): the weight bounds

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lam_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_nonneg

/-- info: 'TDLean.Constructive.Cx.wHR_max' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wHR_max

/-- info: 'TDLean.Constructive.Cx.wHR_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wHR_small

/-- info: 'TDLean.Constructive.Cx.wHR_min' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wHR_min

