/-
  TDLean.Audit.ConstructiveWave703 -- axiom guards for: Selberg phase H2a, the main term (W703).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSelLow

/-! ### W703

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.xH_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xH_zero

/-- info: 'TDLean.Constructive.Cx.mulN_at_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mulN_at_one

/-- info: 'TDLean.Constructive.Cx.alR_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alR_one

/-- info: 'TDLean.Constructive.Cx.exp_neg_one_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_one_le

/-- info: 'TDLean.Constructive.Cx.betaM_zero_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.betaM_zero_ge

/-- info: 'TDLean.Constructive.Cx.rpowH_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpowH_sq

/-- info: 'TDLean.Constructive.Cx.alg_22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alg_22

/-- info: 'TDLean.Constructive.Cx.alg_24' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.alg_24

/-- info: 'TDLean.Constructive.Cx.lowE_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowE_alg

/-- info: 'TDLean.Constructive.Cx.lowE_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lowE_ge
