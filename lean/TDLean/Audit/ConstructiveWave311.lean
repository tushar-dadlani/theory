/-
  TDLean.Audit.ConstructiveWave311 -- axiom guards for: Constructive ladder -- W311: explicit formula EF6d, the residue formula for zeta at height T with explicit parameters.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFParam

/-! ### Constructive ladder -- W311: explicit formula EF6d, the residue formula for zeta at height T with explicit parameters

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qmi_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qmi_le

/-- info: 'TDLean.Constructive.Cx.rootsT_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rootsT_length

/-- info: 'TDLean.Constructive.Cx.qZeM_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qZeM_le

/-- info: 'TDLean.Constructive.Cx.cond_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cond_fin

/-- info: 'TDLean.Constructive.Cx.zE_gen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zE_gen

/-- info: 'TDLean.Constructive.Cx.box_zeta_E' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_zeta_E
