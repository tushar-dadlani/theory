/-
  TDLean.Audit.ConstructiveWave239 -- axiom guards for: Constructive ladder --
  remaining budget hypotheses from Nat conditions

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBudgetRest

/-- info: 'TDLean.Constructive.Cx.ρc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ρc

/-- info: 'TDLean.Constructive.Cx.frac_add_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.frac_add_le

/-- info: 'TDLean.Constructive.Cx.hm0r_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hm0r_ok

/-- info: 'TDLean.Constructive.Cx.mq22' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq22

/-- info: 'TDLean.Constructive.Cx.rho_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho_sq_le

/-- info: 'TDLean.Constructive.Cx.zMb_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zMb_le

/-- info: 'TDLean.Constructive.Cx.hB_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hB_ok

/-- info: 'TDLean.Constructive.Cx.frac_le2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.frac_le2

/-- info: 'TDLean.Constructive.Cx.exp_neg_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_ge

/-- info: 'TDLean.Constructive.Cx.qpw_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qpw_gap

/-- info: 'TDLean.Constructive.Cx.hlam_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hlam_ok

/-- info: 'TDLean.Constructive.Cx.hdom_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hdom_ok

/-- info: 'TDLean.Constructive.Cx.q910' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q910

/-- info: 'TDLean.Constructive.Cx.heps_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.heps_ok

/-- info: 'TDLean.Constructive.Cx.hge_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hge_ok
