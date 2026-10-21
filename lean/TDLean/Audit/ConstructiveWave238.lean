/-
  TDLean.Audit.ConstructiveWave238 -- axiom guards for: Constructive ladder --
  the Taylor error budget from Nat conditions

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBudgetErr

/-- info: 'TDLean.Constructive.Cx.frac_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.frac_le

/-- info: 'TDLean.Constructive.Cx.mq_mul3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_mul3

/-- info: 'TDLean.Constructive.Cx.tErr_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tErr_bd

/-- info: 'TDLean.Constructive.Cx.zErr_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zErr_le
