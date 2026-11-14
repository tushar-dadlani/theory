/-
  TDLean.Audit.ConstructiveWave803 -- axiom guards for: under RH, Xi' cannot vanish at both ends of a fine grid on which Xi stays apart from 0 (the Laguerre inequality on a grid; a consequence of RH; RH stays open).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLaguerreZ

/-! ### W803

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lag_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_step

/-- info: 'TDLean.Constructive.Cx.lag_abs_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_abs_succ

/-- info: 'TDLean.Constructive.Cx.lag_walk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_walk

/-- info: 'TDLean.Constructive.Cx.lag_qpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_qpos

/-- info: 'TDLean.Constructive.Cx.lag_no_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_no_two

/-- info: 'TDLean.Constructive.Cx.lagK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lagK

/-- info: 'TDLean.Constructive.Cx.lagκ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lagκ

/-- info: 'TDLean.Constructive.Cx.lag_params' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_params

/-- info: 'TDLean.Constructive.Cx.lagB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lagB

/-- info: 'TDLean.Constructive.Cx.lag_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_bounds

/-- info: 'TDLean.Constructive.Cx.lag_step_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_step_le

/-- info: 'TDLean.Constructive.Cx.rh_xid_not_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xid_not_two

/-- info: 'TDLean.Constructive.Cx.lag_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lag_neg

/-- info: 'TDLean.Constructive.Cx.rh_xid_not_two_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_xid_not_two_neg
