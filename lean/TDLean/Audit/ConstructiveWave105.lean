/-
  TDLean.Audit.ConstructiveWave105 -- axiom guards for: Constructive ladder --
  complex powers of a real variable.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRealPow

/-! ### Constructive ladder -- (n + tau)^(-w): derivative, endpoint values, recurrence

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm_exp_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_exp_le2

/-- info: 'TDLean.Constructive.Cx.exp_hasDerivOnD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_hasDerivOnD

/-- info: 'TDLean.Constructive.Cx.lg_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_rem

/-- info: 'TDLean.Constructive.Cx.gam_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gam_hasDerivR

/-- info: 'TDLean.Constructive.Cx.upow_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upow_hasDerivR

/-- info: 'TDLean.Constructive.Cx.upow_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upow_zero

/-- info: 'TDLean.Constructive.Cx.upow_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upow_one

/-- info: 'TDLean.Constructive.Cx.hasDerivR_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hasDerivR_add

/-- info: 'TDLean.Constructive.Cx.hasDerivR_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hasDerivR_cmul

/-- info: 'TDLean.Constructive.Cx.upow_mul_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upow_mul_u

/-- info: 'TDLean.Constructive.Cx.upow_deriv_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.upow_deriv_eq
