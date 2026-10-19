/-
  TDLean.Audit.ConstructiveWave156 -- axiom guards for: Constructive ladder --
  dominated bounds for integrals

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIntDom

/-- info: 'TDLean.Constructive.R.abs_le_sub_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_le_sub_add

/-- info: 'TDLean.Constructive.R.le_add_abs_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_add_abs_sub

/-- info: 'TDLean.Constructive.R.sumR_abs2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sumR_abs2

/-- info: 'TDLean.Constructive.R.RS_dom2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.RS_dom2

/-- info: 'TDLean.Constructive.three_err' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.three_err

/-- info: 'TDLean.Constructive.R.integral_dom2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_dom2

/-- info: 'TDLean.Constructive.Cx.intI_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_dom

/-- info: 'TDLean.Constructive.Cx.dsum_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_dom

/-- info: 'TDLean.Constructive.Cx.dLim_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_dom

/-- info: 'TDLean.Constructive.Cx.HInt_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_dom
