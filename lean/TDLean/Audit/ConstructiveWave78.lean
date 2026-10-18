/-
  TDLean.Audit.ConstructiveWave78 -- axiom guards for: Constructive ladder --
  the core of the Cauchy integral formula, `∮ (F(w) − F(z))/(w − z) dw = 0`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCauchyCore

/-! ### Constructive ladder -- one step; `∫ B_τ = 0` on the grid; telescoping;
`∮ (F(w) − F(z))/(w − z) dw = 0`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ofR_mul_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mul_mul

/-- info: 'TDLean.Constructive.Cx.ofR_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_cancel

/-- info: 'TDLean.Constructive.Cx.tau_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tau_abs

/-- info: 'TDLean.Constructive.Cx.tau_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tau_succ

/-- info: 'TDLean.Constructive.Cx.phi_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_zero

/-- info: 'TDLean.Constructive.Cx.A_one_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.A_one_pt

/-- info: 'TDLean.Constructive.Cx.B_zero0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.B_zero0

/-- info: 'TDLean.Constructive.Cx.segw_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.segw_mem

/-- info: 'TDLean.Constructive.Cx.H_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_hasDeriv

/-- info: 'TDLean.Constructive.Cx.ucH_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucH_ex

/-- info: 'TDLean.Constructive.Cx.circH_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circH_zero

/-- info: 'TDLean.Constructive.Cx.circH_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circH_eq

/-- info: 'TDLean.Constructive.Cx.B_zero_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.B_zero_pos

/-- info: 'TDLean.Constructive.Cx.E_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.E_pt

/-- info: 'TDLean.Constructive.Cx.A_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.A_step

/-- info: 'TDLean.Constructive.Cx.telescope_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.telescope_le

/-- info: 'TDLean.Constructive.Cx.cauchy_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchy_core
