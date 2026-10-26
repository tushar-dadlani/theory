/-
  TDLean.Audit.ConstructiveWave485 -- axiom guards for: Selberg A6b: |Y_rho| << B_rho eta W_rho and the multiplicative bound on W_rho.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWbound
import TDLean.Constructive.CxYbound

/-! ### Selberg A6b: |Y_rho| << B_rho eta W_rho and the multiplicative bound on W_rho

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.Yhat_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Yhat_le

/-- info: 'TDLean.Constructive.Cx.T_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.T_le

/-- info: 'TDLean.Constructive.Cx.W_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.W_le

/-- info: 'TDLean.Constructive.Cx.box2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box2

/-- info: 'TDLean.Constructive.Cx.div2_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.div2_eq

/-- info: 'TDLean.Constructive.Cx.int2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int2_le

