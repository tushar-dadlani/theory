/-
  TDLean.Audit.ConstructiveWave210 -- axiom guards for: Constructive ladder --
  zeta continued to Re s > -3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMTail

/-- info: 'TDLean.Constructive.Cx.rpow_shift4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow_shift4

/-- info: 'TDLean.Constructive.Cx.inv_cancel_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_cancel_alg

/-- info: 'TDLean.Constructive.Cx.mq_inv_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_inv_le1

/-- info: 'TDLean.Constructive.Cx.emterm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emterm_le

/-- info: 'TDLean.Constructive.Cx.emtail_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emtail_dbound

/-- info: 'TDLean.Constructive.Cx.zetaE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE
