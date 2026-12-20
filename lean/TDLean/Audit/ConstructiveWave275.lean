/-
  TDLean.Audit.ConstructiveWave275 -- axiom guards for: Constructive ladder --
  fixed-point evaluator for cos

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCosFix

/-- info: 'TDLean.Constructive.R.ofSeries_ofQ_closeM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ofSeries_ofQ_closeM

/-- info: 'TDLean.Constructive.R.cos_ofQ_geM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_ofQ_geM

/-- info: 'TDLean.Constructive.R.cos_ofQ_leM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_ofQ_leM

/-- info: 'TDLean.Constructive.Cx.cosLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosLo

/-- info: 'TDLean.Constructive.Cx.cosHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosHi

/-- info: 'TDLean.Constructive.Cx.cosLo_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosLo_le

/-- info: 'TDLean.Constructive.Cx.cosHi_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cosHi_ge

/-- info: 'TDLean.Constructive.Cx.cos_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_lo

/-- info: 'TDLean.Constructive.Cx.cos_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cos_hi
