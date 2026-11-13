/-
  TDLean.Audit.ConstructiveWave795 -- axiom guards for: |ξ| is nondecreasing to the right in the half-plane `Re w ≥ 4` (W795): real calculus
  `R.far_mono_of_deriv` (`F′ ≥ 0` gives `F x ≤ F y`), `R.far_exp_lin`, `R.far_growth` (`q·N ≤ N′` gives
  `exp (q (y − x))·N x ≤ N y`); horizontal lines `Cx.far_line_re`, `Cx.far_line_im`, `Cx.far_normSq_deriv`
  (`d/dt |F (t + iy)|² = 2 Re (G · conj F)(t + iy)`); for ξ: `Cx.xi_far_mono`
  (`|Xi (x₁ + iy)|² ≤ |Xi (x₂ + iy)|²` for `4 ≤ x₁ ≤ x₂`) and `Cx.xi_far_mono_strict` (with the factor
  `exp ((2/10)(x₂ − x₁))`). Unconditional statements about the half-plane `Re s ≥ 8`, where ξ has no zeros for
  an elementary reason; nothing about the critical strip

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiFarMono

/-! ### W795

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.far_mono_of_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.far_mono_of_deriv

/-- info: 'TDLean.Constructive.R.far_exp_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.far_exp_lin

/-- info: 'TDLean.Constructive.R.far_growth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.far_growth

/-- info: 'TDLean.Constructive.Cx.far_line_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_line_ball

/-- info: 'TDLean.Constructive.Cx.far_line_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_line_rem

/-- info: 'TDLean.Constructive.Cx.far_line_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_line_re

/-- info: 'TDLean.Constructive.Cx.far_line_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_line_im

/-- info: 'TDLean.Constructive.Cx.far_normSq_line_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_normSq_line_resp

/-- info: 'TDLean.Constructive.Cx.far_normSq_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_normSq_bd

/-- info: 'TDLean.Constructive.Cx.far_two_re_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_two_re_bd

/-- info: 'TDLean.Constructive.Cx.far_normSq_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_normSq_deriv

/-- info: 'TDLean.Constructive.Cx.far_two_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_two_re_nonneg

/-- info: 'TDLean.Constructive.Cx.far_two_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_two_re_ge

/-- info: 'TDLean.Constructive.Cx.xi_far_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_far_mono

/-- info: 'TDLean.Constructive.Cx.xi_far_mono_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_far_mono_strict
