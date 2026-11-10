/-
  TDLean.Audit.ConstructiveWave750 -- axiom guards for: the verified prefix of the target, the first 47 searches halt (W750).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHPrefix

/-! ### W750

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pfx_inv_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfx_inv_norm

/-- info: 'TDLean.Constructive.Cx.pfx_caseA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfx_caseA

/-- info: 'TDLean.Constructive.Cx.pfx_caseC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfx_caseC

/-- info: 'TDLean.Constructive.Cx.pfx_caseB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfx_caseB

/-- info: 'TDLean.Constructive.Cx.pfx_region' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfx_region

/-- info: 'TDLean.Constructive.Cx.pfx_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pfx_complete

/-- info: 'TDLean.Constructive.Cx.rh_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_prefix
