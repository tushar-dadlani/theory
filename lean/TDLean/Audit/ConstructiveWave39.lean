/-
  TDLean.Audit.ConstructiveWave39 -- axiom guards for: Constructive ladder -- complex derivatives.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDeriv

/-! ### Constructive ladder -- `Cx.HasDerivOn`; rules; Cauchy–Riemann; `exp' = exp` on `ℂ`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm

/-- info: 'TDLean.Constructive.Cx.norm_add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_add_le

/-- info: 'TDLean.Constructive.Cx.norm_mul_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_mul_le

/-- info: 'TDLean.Constructive.Cx.HasDerivOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.congr

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.const

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.id

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.add

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.const_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.const_mul

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.line

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.re_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.re_real

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.im_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.im_real

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.re_imag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.re_imag

/-- info: 'TDLean.Constructive.Cx.HasDerivOn.im_imag' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivOn.im_imag

/-- info: 'TDLean.Constructive.R.ofSeries_quad2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofSeries_quad2

/-- info: 'TDLean.Constructive.R.exp_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_rem

/-- info: 'TDLean.Constructive.Cx.exp_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_rem

/-- info: 'TDLean.Constructive.Cx.norm_exp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_exp_le

/-- info: 'TDLean.Constructive.Cx.exp_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_hasDeriv
