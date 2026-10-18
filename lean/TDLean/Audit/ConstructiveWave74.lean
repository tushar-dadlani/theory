/-
  TDLean.Audit.ConstructiveWave74 -- axiom guards for: Constructive ladder --
  circle integrals `∮ F(w) dw` and `∮ G' = 0`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCircle

/-! ### Constructive ladder -- `e(t) = e^{2πit}`; a chain rule along real paths; `∮ G' = 0`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ee_trig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_trig

/-- info: 'TDLean.Constructive.Cx.ee_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_zero

/-- info: 'TDLean.Constructive.Cx.ee_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_one

/-- info: 'TDLean.Constructive.Cx.norm_ee_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ee_le

/-- info: 'TDLean.Constructive.Cx.norm_c2pi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_c2pi_le

/-- info: 'TDLean.Constructive.Cx.ee_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_hasDerivR

/-- info: 'TDLean.Constructive.Cx.chainR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chainR

/-- info: 'TDLean.Constructive.Cx.cpath_hasDerivR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cpath_hasDerivR

/-- info: 'TDLean.Constructive.Cx.norm_dpath_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_dpath_le

/-- info: 'TDLean.Constructive.Cx.circ_deriv_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circ_deriv_zero

/-- info: 'TDLean.Constructive.Cx.ee_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ee_lip

/-- info: 'TDLean.Constructive.Cx.small_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.small_mul

/-- info: 'TDLean.Constructive.Cx.circG_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circG_uc
