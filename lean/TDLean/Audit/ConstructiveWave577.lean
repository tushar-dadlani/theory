/-
  TDLean.Audit.ConstructiveWave577 -- axiom guards for: Constructive W577: the winding number is a natural number.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindNonneg

/-! ### Constructive W577: the winding number is a natural number

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HoloR.smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.smul

/-- info: 'TDLean.Constructive.Cx.wF_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wF_smul

/-- info: 'TDLean.Constructive.Cx.windI_smul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.windI_smul

/-- info: 'TDLean.Constructive.Cx.sclP_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sclP_length

/-- info: 'TDLean.Constructive.Cx.sclK_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sclK_norm

/-- info: 'TDLean.Constructive.Cx.scl_der' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.scl_der

/-- info: 'TDLean.Constructive.Cx.sclP_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sclP_lead

/-- info: 'TDLean.Constructive.Cx.scl_approx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.scl_approx

/-- info: 'TDLean.Constructive.Cx.wind_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wind_nonneg

