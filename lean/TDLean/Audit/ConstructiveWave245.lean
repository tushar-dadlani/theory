/-
  TDLean.Audit.ConstructiveWave245 -- axiom guards for: Constructive ladder --
  zeta bounded below along the horizontal sides

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaSide

/-- info: 'TDLean.Constructive.Cx.zetaC_norm_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaC_norm_conj

/-- info: 'TDLean.Constructive.Cx.inv_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_div

/-- info: 'TDLean.Constructive.Cx.qneg_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qneg_flip

/-- info: 'TDLean.Constructive.Cx.abs_btw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_btw

/-- info: 'TDLean.Constructive.Cx.yC_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yC_ge

/-- info: 'TDLean.Constructive.Cx.yC_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.yC_le

/-- info: 'TDLean.Constructive.Cx.s17' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.s17

/-- info: 'TDLean.Constructive.Cx.ofQ_sub'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofQ_sub'

/-- info: 'TDLean.Constructive.Cx.zC_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zC_line

/-- info: 'TDLean.Constructive.Cx.zC_line_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zC_line_conj

/-- info: 'TDLean.Constructive.Cx.zC_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zC_right
