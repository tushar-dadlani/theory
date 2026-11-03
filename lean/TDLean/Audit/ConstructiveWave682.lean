/-
  TDLean.Audit.ConstructiveWave682 -- axiom guards for: ‖(s−1)ζ_E(s)‖ ≤ 330(T+8)³2^⌈L/8⌉ at the left samples
  by the Stirling ratio (W682).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFELeftT2

/-! ### `Cx.rho2_le`, `Cx.lgY_quarter`, `Cx.fe_nat_core`, `Cx.fe_T_conv`, `Cx.E_left_T2` (W682)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rho2_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho2_le

/-- info: 'TDLean.Constructive.Cx.lgY_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lgY_quarter

/-- info: 'TDLean.Constructive.Cx.fe_nat_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_nat_core

/-- info: 'TDLean.Constructive.Cx.fe_nat2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_nat2

/-- info: 'TDLean.Constructive.Cx.fe_T_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_T_conv

/-- info: 'TDLean.Constructive.Cx.E_left_T2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.E_left_T2
