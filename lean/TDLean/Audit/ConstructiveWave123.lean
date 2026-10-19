/-
  TDLean.Audit.ConstructiveWave123 -- axiom guards for: Constructive ladder --
  the Gamma function as an integral over the real line.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGamma

/-! ### Constructive ladder -- `Γ`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.exp_sub_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_sub_le

/-- info: 'TDLean.Constructive.Cx.gu_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gu_lip

/-- info: 'TDLean.Constructive.Cx.phi_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phi_uc

/-- info: 'TDLean.Constructive.Cx.pw_le_fact_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_le_fact_exp

/-- info: 'TDLean.Constructive.Cx.gexp_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gexp_bound

/-- info: 'TDLean.Constructive.Cx.gR_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gR_bound

/-- info: 'TDLean.Constructive.Cx.exp_neg_lin_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_lin_le

/-- info: 'TDLean.Constructive.Cx.gL_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gL_bound
