/-
  TDLean.Audit.ConstructiveWave1220 -- axiom guards for: a lower bound for Ξ off the critical strip with Gaussian growth (dbl_gam, dbn_low); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNLow

/-! ### W1220

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbl_piHalf_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_piHalf_nn

/-- info: 'TDLean.Constructive.Cx.dbLE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbLE

/-- info: 'TDLean.Constructive.Cx.dbl_E_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_E_nn

/-- info: 'TDLean.Constructive.Cx.dbl_expE_le1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_expE_le1

/-- info: 'TDLean.Constructive.Cx.dbl_mulc_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_mulc_le

/-- info: 'TDLean.Constructive.Cx.dbl_low_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_low_aux

/-- info: 'TDLean.Constructive.Cx.dbl_high_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_high_aux

/-- info: 'TDLean.Constructive.Cx.dbl_gline' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_gline

/-- info: 'TDLean.Constructive.Cx.dbl_nsq_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_nsq_re

/-- info: 'TDLean.Constructive.Cx.dbl_div_aux' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_div_aux

/-- info: 'TDLean.Constructive.Cx.dbl_gam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_gam

/-- info: 'TDLean.Constructive.Cx.dbl_inv_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_inv_of

/-- info: 'TDLean.Constructive.Cx.dbl_expT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_expT

/-- info: 'TDLean.Constructive.Cx.dbl_R_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_R_mul

/-- info: 'TDLean.Constructive.Cx.dbl_ofQ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_ofQ_mul

/-- info: 'TDLean.Constructive.Cx.dbl_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_re_le

/-- info: 'TDLean.Constructive.Cx.dbl_nsq_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_nsq_half

/-- info: 'TDLean.Constructive.Cx.dbl_wre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_wre

/-- info: 'TDLean.Constructive.Cx.dbl_wim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_wim

/-- info: 'TDLean.Constructive.Cx.dbl_p1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_p1

/-- info: 'TDLean.Constructive.Cx.dbl_Q3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_Q3

/-- info: 'TDLean.Constructive.Cx.dbl_Q5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_Q5

/-- info: 'TDLean.Constructive.Cx.dbLA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbLA

/-- info: 'TDLean.Constructive.Cx.dbl_xi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_xi

/-- info: 'TDLean.Constructive.Cx.dbl_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_even

/-- info: 'TDLean.Constructive.Cx.dbn_low0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_low0

/-- info: 'TDLean.Constructive.Cx.dbLK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbLK

/-- info: 'TDLean.Constructive.Cx.dbl_3pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_3pow

/-- info: 'TDLean.Constructive.Cx.dbl_LA_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbl_LA_le

/-- info: 'TDLean.Constructive.Cx.dbn_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_low
