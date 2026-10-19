/-
  TDLean.Audit.ConstructiveWave169 -- axiom guards for: Constructive ladder --
  Kneser's lemma for monic polynomials

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKneser

/-- info: 'TDLean.Constructive.Cx.inv_le_of_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_le_of_ge

/-- info: 'TDLean.Constructive.Cx.inv_ge_of_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_ge_of_le

/-- info: 'TDLean.Constructive.Cx.invSucc_mul_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.invSucc_mul_ge

/-- info: 'TDLean.Constructive.Cx.kC_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kC_nonneg

/-- info: 'TDLean.Constructive.Cx.kC_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kC_bound

/-- info: 'TDLean.Constructive.Cx.kC_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kC_top

/-- info: 'TDLean.Constructive.Cx.kA_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kA_eq

/-- info: 'TDLean.Constructive.Cx.kn_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kn_facts

/-- info: 'TDLean.Constructive.Cx.kn_A1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kn_A1

/-- info: 'TDLean.Constructive.Cx.kn_A2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kn_A2

/-- info: 'TDLean.Constructive.Cx.kn_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kn_dom

/-- info: 'TDLean.Constructive.Cx.kn_bk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kn_bk

/-- info: 'TDLean.Constructive.Cx.kn_taun' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kn_taun

/-- info: 'TDLean.Constructive.Cx.kneser' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kneser
