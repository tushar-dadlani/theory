/-
  TDLean.Audit.ConstructiveWave237 -- axiom guards for: Constructive ladder --
  numeric tools for the zeta budget

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBudgetTools

/-- info: 'TDLean.Constructive.Cx.R.lt_of_le_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.lt_of_le_q

/-- info: 'TDLean.Constructive.Cx.lt_blen' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lt_blen

/-- info: 'TDLean.Constructive.Cx.exp_one_le_E1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_one_le_E1

/-- info: 'TDLean.Constructive.Cx.exp_mq_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_mq_eqv

/-- info: 'TDLean.Constructive.Cx.exp_le_E1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_le_E1

/-- info: 'TDLean.Constructive.Cx.exp_ge_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ge_two_pow

/-- info: 'TDLean.Constructive.Cx.lnat_le_pow2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lnat_le_pow2

/-- info: 'TDLean.Constructive.Cx.taylor_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.taylor_small

/-- info: 'TDLean.Constructive.Cx.bern' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bern

/-- info: 'TDLean.Constructive.Cx.bern_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bern_half

/-- info: 'TDLean.Constructive.Cx.inv_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_pow

/-- info: 'TDLean.Constructive.Cx.rpow16_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow16_le
