/-
  TDLean.Audit.ConstructiveWave1184 -- axiom guards for: ξ bounded below in a zero-free strip (wc_xi_low); Move 18 Θ converse

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinConvC

/-! ### W1184

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wc_inv_of_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_inv_of_one_le

/-- info: 'TDLean.Constructive.Cx.wcFarC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wcFarC

/-- info: 'TDLean.Constructive.Cx.wc_far_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_far_low

/-- info: 'TDLean.Constructive.Cx.wc_gap12' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_gap12

/-- info: 'TDLean.Constructive.Cx.wc_xi_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wc_xi_low
