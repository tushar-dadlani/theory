/-
  TDLean.Audit.ConstructiveWave126 -- axiom guards for: Constructive ladder --
  substitutions in integrals and half-line integrals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLineShift

/-! ### Constructive ladder -- substitutions, `∫_0^∞`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.integral_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_shift

/-- info: 'TDLean.Constructive.R.sumR_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR_rev

/-- info: 'TDLean.Constructive.R.RS_right_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.RS_right_close

/-- info: 'TDLean.Constructive.R.integral_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_refl

/-- info: 'TDLean.Constructive.Cx.intI_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_shift

/-- info: 'TDLean.Constructive.Cx.intI_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_refl

/-- info: 'TDLean.Constructive.Cx.dLim_eqv_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_eqv_of

/-- info: 'TDLean.Constructive.Cx.dLim_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_congr

/-- info: 'TDLean.Constructive.Cx.dLim_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_add

/-- info: 'TDLean.Constructive.Cx.dLim_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_cmul

/-- info: 'TDLean.Constructive.Cx.dLim_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_succ

/-- info: 'TDLean.Constructive.Cx.locuc_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_respects

/-- info: 'TDLean.Constructive.Cx.HInt_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_congr

/-- info: 'TDLean.Constructive.Cx.HInt_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_add

/-- info: 'TDLean.Constructive.Cx.HInt_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_cmul

/-- info: 'TDLean.Constructive.R.integral_endpoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_endpoints

/-- info: 'TDLean.Constructive.Cx.intI_endpoints' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_endpoints

/-- info: 'TDLean.Constructive.Cx.shift_piece' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_piece

/-- info: 'TDLean.Constructive.Cx.HInt_shiftQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_shiftQ
