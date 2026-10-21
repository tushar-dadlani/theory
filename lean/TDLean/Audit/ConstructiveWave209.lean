/-
  TDLean.Audit.ConstructiveWave209 -- axiom guards for: Constructive ladder --
  second-order Euler-Maclaurin term of zeta

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMTerm

/-- info: 'TDLean.Constructive.Cx.exp_lgap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_lgap

/-- info: 'TDLean.Constructive.Cx.exp_neg_lgap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_lgap

/-- info: 'TDLean.Constructive.Cx.cexp_lgap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cexp_lgap

/-- info: 'TDLean.Constructive.Cx.cexp_neg_lgap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cexp_neg_lgap

/-- info: 'TDLean.Constructive.Cx.npow_succ_s' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_succ_s

/-- info: 'TDLean.Constructive.Cx.emterm_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emterm_id
