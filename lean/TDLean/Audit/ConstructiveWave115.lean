/-
  TDLean.Audit.ConstructiveWave115 -- axiom guards for: Constructive ladder --
  the prime number theorem in Chebyshev's form, theta(N) ~ N.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPNT

/-! ### Constructive ladder -- `θ(N) ~ N`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.re_int_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_int_ge

/-- info: 'TDLean.Constructive.Cx.re_int_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_int_le

/-- info: 'TDLean.Constructive.Cx.tint_s1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tint_s1

/-- info: 'TDLean.Constructive.Cx.tI_big' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tI_big

/-- info: 'TDLean.Constructive.Cx.tI_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tI_small

/-- info: 'TDLean.Constructive.Cx.sum_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_ge

/-- info: 'TDLean.Constructive.Cx.sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sum_le

/-- info: 'TDLean.Constructive.Cx.theta_upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_upper

/-- info: 'TDLean.Constructive.Cx.theta_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_lower

/-- info: 'TDLean.Constructive.Cx.pnt_theta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pnt_theta

/-- info: 'TDLean.Constructive.Cx.npow_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_ball

/-- info: 'TDLean.Constructive.Cx.J_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.J_ball

/-- info: 'TDLean.Constructive.Cx.hd_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hd_ball

/-- info: 'TDLean.Constructive.Cx.gH_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gH_bd
