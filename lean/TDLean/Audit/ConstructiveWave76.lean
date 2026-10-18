/-
  TDLean.Audit.ConstructiveWave76 -- axiom guards for: Constructive ladder --
  integral bounds; a uniform derivative makes `F` Lipschitz and `F'` uniformly continuous.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCauchyPrep

/-! ### Constructive ladder -- `‖∫ g‖ ≤ 2c`; `F` Lipschitz; `F'` uniformly continuous

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.total_eqvQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.total_eqvQ

/-- info: 'TDLean.Constructive.R.integral_abs_le_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_abs_le_q

/-- info: 'TDLean.Constructive.Cx.shift_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_sub

/-- info: 'TDLean.Constructive.Cx.int01_bound_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_bound_q

/-- info: 'TDLean.Constructive.Cx.deriv_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_lip

/-- info: 'TDLean.Constructive.Cx.deriv_ucF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_ucF

/-- info: 'TDLean.Constructive.Cx.q_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_small

/-- info: 'TDLean.Constructive.Cx.deriv_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.deriv_uc
