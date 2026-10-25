/-
  TDLean.Audit.ConstructiveWave403 -- axiom guards for: Constructive ladder -- W403: a zero-free half-plane gives psi(x) = x + O(x^sigma1 log^2 x).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFHRate

/-! ### Constructive ladder -- W403: a zero-free half-plane gives psi(x) = x + O(x^sigma1 log^2 x)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.exp_xlog' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_xlog

/-- info: 'TDLean.Constructive.Cx.expc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expc_le

/-- info: 'TDLean.Constructive.Cx.expσ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expσ_le

/-- info: 'TDLean.Constructive.Cx.log2_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log2_cube

/-- info: 'TDLean.Constructive.Cx.eHz_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eHz_le

/-- info: 'TDLean.Constructive.Cx.perr_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perr_le

/-- info: 'TDLean.Constructive.Cx.psi_rate_b' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_rate_b

