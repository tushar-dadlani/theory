/-
  TDLean.Audit.ConstructiveWave127 -- axiom guards for: Constructive ladder --
  integrals over the line and their translation invariance.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLineReal

/-! ### Constructive ladder -- `∫_ℝ`, translations

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.decay_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.decay_shift

/-- info: 'TDLean.Constructive.Cx.LInt_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_congr

/-- info: 'TDLean.Constructive.Cx.LInt_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_neg

/-- info: 'TDLean.Constructive.Cx.Bq_refl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Bq_refl

/-- info: 'TDLean.Constructive.Cx.LInt_shiftQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_shiftQ

/-- info: 'TDLean.Constructive.R.exists_rat_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exists_rat_near

/-- info: 'TDLean.Constructive.Cx.HInt_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_close

/-- info: 'TDLean.Constructive.Cx.LInt_shiftR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_shiftR

/-- info: 'TDLean.Constructive.Cx.LInt_shift_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_shift_pow
