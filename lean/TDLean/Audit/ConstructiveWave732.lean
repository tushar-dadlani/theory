/-
  TDLean.Audit.ConstructiveWave732 -- axiom guards for: the numbers of the Poisson–Jensen side bound (W732).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZNum

/-! ### W732

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.exp_le_frac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_le_frac

/-- info: 'TDLean.Constructive.Cx.exp_pw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_pw_le

/-- info: 'TDLean.Constructive.Cx.exp_pw_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_pw_ge

/-- info: 'TDLean.Constructive.Cx.exp_l0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_l0

/-- info: 'TDLean.Constructive.Cx.exp_LR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_LR

/-- info: 'TDLean.Constructive.Cx.exp_Ll' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_Ll

/-- info: 'TDLean.Constructive.Cx.expn_le_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expn_le_inv

/-- info: 'TDLean.Constructive.Cx.log35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log35

/-- info: 'TDLean.Constructive.Cx.exp_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_c1

/-- info: 'TDLean.Constructive.Cx.exp_c2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_c2

/-- info: 'TDLean.Constructive.Cx.exp_L2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_L2

/-- info: 'TDLean.Constructive.Cx.pw_negR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_negR

/-- info: 'TDLean.Constructive.Cx.segY_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.segY_bd

/-- info: 'TDLean.Constructive.Cx.segY_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.segY_sum

/-- info: 'TDLean.Constructive.Cx.swKc_seg_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.swKc_seg_le

/-- info: 'TDLean.Constructive.Cx.R.ucOn_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.ucOn_shift

/-- info: 'TDLean.Constructive.Cx.num_seg0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_seg0

/-- info: 'TDLean.Constructive.Cx.num_seg1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_seg1

/-- info: 'TDLean.Constructive.Cx.num_seg2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_seg2

/-- info: 'TDLean.Constructive.Cx.num_seg3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_seg3

/-- info: 'TDLean.Constructive.Cx.num_seg4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_seg4

/-- info: 'TDLean.Constructive.Cx.num_out1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_out1

/-- info: 'TDLean.Constructive.Cx.num_out2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_out2

/-- info: 'TDLean.Constructive.Cx.num_out3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_out3

/-- info: 'TDLean.Constructive.Cx.num_l0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_l0

/-- info: 'TDLean.Constructive.Cx.num_qb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_qb

/-- info: 'TDLean.Constructive.Cx.num_inr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_inr

/-- info: 'TDLean.Constructive.Cx.num_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.num_D
