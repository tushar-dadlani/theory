/-
  TDLean.Audit.ConstructiveWave489 -- axiom guards for: A6g (Selberg): Euler product of f_N(a)/a^2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEulerF

/-! ### A6g (Selberg): Euler product of f_N(a)/a^2

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.T_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.T_inv

/-- info: 'TDLean.Constructive.Cx.Tf_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Tf_le

/-- info: 'TDLean.Constructive.Cx.prodK_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prodK_le

/-- info: 'TDLean.Constructive.Cx.zprodK_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zprodK_eq

/-- info: 'TDLean.Constructive.Cx.sumF_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumF_le

