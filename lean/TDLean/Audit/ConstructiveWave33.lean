/-
  TDLean.Audit.ConstructiveWave33 -- axiom guards for: Constructive ladder -- the complex
  logarithm.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ComplexLog

/-! ### Constructive ladder -- persistence; `cos (arctan t) > 0`; `exp (log z) = z`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.PosBound.nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.PosBound.nonneg

/-- info: 'TDLean.Constructive.R.PosBound.ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.PosBound.ge

/-- info: 'TDLean.Constructive.R.posBound_of_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.posBound_of_ge

/-- info: 'TDLean.Constructive.R.nonneg_of_mul_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.nonneg_of_mul_pos

/-- info: 'TDLean.Constructive.R.ge_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ge_of_sq

/-- info: 'TDLean.Constructive.R.eqv_of_sq_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_of_sq_eqv

/-- info: 'TDLean.Constructive.R.persist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.persist

/-- info: 'TDLean.Constructive.R.cos_arctan_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_arctan_sq

/-- info: 'TDLean.Constructive.R.cos_arctan_ge_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_arctan_ge_on

/-- info: 'TDLean.Constructive.R.cos_arctan_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_arctan_ge

/-- info: 'TDLean.Constructive.R.PosBound.sumSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.PosBound.sumSq

/-- info: 'TDLean.Constructive.Cx.log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log

/-- info: 'TDLean.Constructive.R.exp_half_log_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_half_log_sq

/-- info: 'TDLean.Constructive.R.log_re_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_re_sq

/-- info: 'TDLean.Constructive.Cx.exp_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_log
