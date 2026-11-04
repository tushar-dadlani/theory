/-
  TDLean.Audit.ConstructiveWave723 -- axiom guards for: the model along the segment, pointwise (sharp Turing sides 6) (W723).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSegPt

/-! ### W723

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ns_prodL_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_prodL_low

/-- info: 'TDLean.Constructive.Cx.linX_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.linX_low

/-- info: 'TDLean.Constructive.Cx.exp_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_four

/-- info: 'TDLean.Constructive.Cx.segM_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.segM_pt

/-- info: 'TDLean.Constructive.Cx.inner_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inner_sq

/-- info: 'TDLean.Constructive.Cx.inner_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inner_exp

/-- info: 'TDLean.Constructive.Cx.sumIn_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumIn_exp

/-- info: 'TDLean.Constructive.Cx.swKc_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.swKc_sum

/-- info: 'TDLean.Constructive.Cx.swKc_re_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.swKc_re_sum
