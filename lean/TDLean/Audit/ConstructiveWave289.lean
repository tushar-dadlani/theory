/-
  TDLean.Audit.ConstructiveWave289 -- axiom guards for: Constructive ladder -- W289: the log-derivative of zeta from its polynomial model, with an explicit error.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogDerivCmp

/-! ### Constructive ladder -- W289: the log-derivative of zeta from its polynomial model, with an explicit error

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xgc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xgc_alg

/-- info: 'TDLean.Constructive.Cx.finc_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.finc_alg

/-- info: 'TDLean.Constructive.Cx.logd_cmp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_cmp

/-- info: 'TDLean.Constructive.Cx.wkp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wkp_alg

/-- info: 'TDLean.Constructive.Cx.logd_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_model

