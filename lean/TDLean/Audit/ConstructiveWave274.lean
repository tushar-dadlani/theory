/-
  TDLean.Audit.ConstructiveWave274 -- axiom guards for: Constructive ladder --
  fixed-point evaluator for exp

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxExpFix

/-- info: 'TDLean.Constructive.Cx.rdn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rdn

/-- info: 'TDLean.Constructive.Cx.rup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rup

/-- info: 'TDLean.Constructive.Cx.rdn_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rdn_le

/-- info: 'TDLean.Constructive.Cx.rup_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rup_ge

/-- info: 'TDLean.Constructive.Cx.rdn_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rdn_nonneg

/-- info: 'TDLean.Constructive.Cx.tmLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tmLo

/-- info: 'TDLean.Constructive.Cx.tmHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tmHi

/-- info: 'TDLean.Constructive.Cx.tayLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tayLo

/-- info: 'TDLean.Constructive.Cx.tayHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tayHi

/-- info: 'TDLean.Constructive.Cx.mul3_leQ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mul3_leQ

/-- info: 'TDLean.Constructive.Cx.tmLo_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tmLo_spec

/-- info: 'TDLean.Constructive.Cx.tm_nonneg'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_nonneg'

/-- info: 'TDLean.Constructive.Cx.tmHi_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tmHi_spec

/-- info: 'TDLean.Constructive.Cx.tayLo_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tayLo_le

/-- info: 'TDLean.Constructive.Cx.tayHi_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tayHi_ge

/-- info: 'TDLean.Constructive.Cx.exp_lo_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_lo_pos

/-- info: 'TDLean.Constructive.Cx.exp_hi_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_hi_pos

/-- info: 'TDLean.Constructive.Cx.exp_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_inv

/-- info: 'TDLean.Constructive.Cx.exp_neg_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_lo

/-- info: 'TDLean.Constructive.Cx.exp_neg_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_hi
