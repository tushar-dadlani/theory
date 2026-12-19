/-
  TDLean.Audit.ConstructiveWave1216 -- axiom guards for: the coefficients of cosh^n: two-sided bounds (dbrC, dbr_up, dbr_lo); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNRad

/-! ### W1216

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbrC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrC

/-- info: 'TDLean.Constructive.Cx.dbr_sum_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_sum_nonneg

/-- info: 'TDLean.Constructive.Cx.dbr_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_nonneg

/-- info: 'TDLean.Constructive.Cx.dbr_tm2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_tm2

/-- info: 'TDLean.Constructive.Cx.dbr_half' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_half

/-- info: 'TDLean.Constructive.Cx.dbr_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_up

/-- info: 'TDLean.Constructive.Cx.dbrF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrF

/-- info: 'TDLean.Constructive.Cx.dbrF_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrF_succ

/-- info: 'TDLean.Constructive.Cx.dbrF_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrF_le

/-- info: 'TDLean.Constructive.Cx.dbr_sum_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_sum_ge

/-- info: 'TDLean.Constructive.Cx.dbr_lo_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_lo_q

/-- info: 'TDLean.Constructive.Cx.dbr_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbr_lo

/-- info: 'TDLean.Constructive.Cx.dbrF_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbrF_pow
