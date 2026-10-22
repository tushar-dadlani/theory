/-
  TDLean.Audit.ConstructiveWave272 -- axiom guards for: Constructive ladder --
  certified enclosures of exp at rationals

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxExpCert

/-- info: 'TDLean.Constructive.R.exp_ofQ_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_ofQ_close

/-- info: 'TDLean.Constructive.R.exp_ofQ_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_ofQ_ge

/-- info: 'TDLean.Constructive.R.exp_ofQ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_ofQ_le

/-- info: 'TDLean.Constructive.Cx.e3_ge16' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e3_ge16
