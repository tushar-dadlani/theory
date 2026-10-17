/-
  TDLean.Audit.ConstructiveWave45 -- axiom guards for: Constructive ladder -- `exp z = Σ zⁿ/n!`
  on `ℂ`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxExpSeries

/-! ### Constructive ladder -- a zero derivative gives a constant on `ℂ`; `exp = Σ zⁿ/n!`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.const_of_deriv_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.const_of_deriv_zero

/-- info: 'TDLean.Constructive.Cx.CauchySeq.lim_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.CauchySeq.lim_const

/-- info: 'TDLean.Constructive.Cx.psum_coeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_coeff

/-- info: 'TDLean.Constructive.Cx.psum_at_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_at_zero

/-- info: 'TDLean.Constructive.Cx.psum_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_norm

/-- info: 'TDLean.Constructive.Cx.ecoef_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ecoef_exp

/-- info: 'TDLean.Constructive.Cx.ecoef_d' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ecoef_d

/-- info: 'TDLean.Constructive.Cx.expS_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expS_hasDeriv

/-- info: 'TDLean.Constructive.Cx.expS_mul_hasDeriv_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expS_mul_hasDeriv_zero

/-- info: 'TDLean.Constructive.Cx.exp_eqv_expS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_eqv_expS
