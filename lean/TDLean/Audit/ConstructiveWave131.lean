/-
  TDLean.Audit.ConstructiveWave131 -- axiom guards for: Constructive ladder --
  truncations and rescaling of line integrals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxScale

/-! ### Constructive ladder -- truncations, rescaling

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hpiece_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpiece_dsum

/-- info: 'TDLean.Constructive.Cx.hpiece_dsum_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpiece_dsum_neg

/-- info: 'TDLean.Constructive.Cx.LInt_trunc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_trunc

/-- info: 'TDLean.Constructive.R.integral_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_scale

/-- info: 'TDLean.Constructive.Cx.intI_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_scale

/-- info: 'TDLean.Constructive.Cx.LInt_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_scale
