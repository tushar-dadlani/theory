/-
  TDLean.Audit.ConstructiveWave175 -- axiom guards for: Constructive ladder --
  the winding number of a rectangle around a real point: 1 inside, 0 outside

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWindVal

/-- info: 'TDLean.Constructive.Cx.ucs_congr'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ucs_congr'

/-- info: 'TDLean.Constructive.Cx.pbox_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox_shift

/-- info: 'TDLean.Constructive.Cx.kern1_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern1_ucs

/-- info: 'TDLean.Constructive.Cx.wint_ctr_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wint_ctr_in

/-- info: 'TDLean.Constructive.Cx.wint_ctr_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wint_ctr_out

/-- info: 'TDLean.Constructive.Cx.Q.clampR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q.clampR

/-- info: 'TDLean.Constructive.Cx.Q.sub_le_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q.sub_le_nn

/-- info: 'TDLean.Constructive.Cx.Q.clampR_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q.clampR_in

/-- info: 'TDLean.Constructive.Cx.Q.clampR_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q.clampR_near

/-- info: 'TDLean.Constructive.Cx.Q.le_of_not_lt'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Q.le_of_not_lt'

/-- info: 'TDLean.Constructive.Cx.R.abs_ofQ_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.abs_ofQ_eqv

/-- info: 'TDLean.Constructive.Cx.R.abs_neg_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.abs_neg_eqv

/-- info: 'TDLean.Constructive.Cx.R.neg_le_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.neg_le_abs

/-- info: 'TDLean.Constructive.Cx.edge_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edge_close

/-- info: 'TDLean.Constructive.Cx.far_contra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_contra

/-- info: 'TDLean.Constructive.Cx.four_le_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.four_le_abs

/-- info: 'TDLean.Constructive.Cx.int_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_close

/-- info: 'TDLean.Constructive.Cx.wq_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wq_small

/-- info: 'TDLean.Constructive.Cx.near_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_abs

/-- info: 'TDLean.Constructive.Cx.pbox_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox_q

/-- info: 'TDLean.Constructive.Cx.pbox_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pbox_succ

/-- info: 'TDLean.Constructive.Cx.ctr_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ctr_near

/-- info: 'TDLean.Constructive.Cx.eps2_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eps2_nonneg

/-- info: 'TDLean.Constructive.Cx.lip_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lip_le_one

/-- info: 'TDLean.Constructive.Cx.in_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_of

/-- info: 'TDLean.Constructive.Cx.out_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.out_lo

/-- info: 'TDLean.Constructive.Cx.out_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.out_hi

/-- info: 'TDLean.Constructive.Cx.far_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_lo

/-- info: 'TDLean.Constructive.Cx.far_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_hi

/-- info: 'TDLean.Constructive.Cx.edge_v' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edge_v

/-- info: 'TDLean.Constructive.Cx.edge_h' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edge_h

/-- info: 'TDLean.Constructive.Cx.ofR_mq1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mq1

/-- info: 'TDLean.Constructive.Cx.ofR_mq0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mq0

/-- info: 'TDLean.Constructive.Cx.c2pi_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2pi_one

/-- info: 'TDLean.Constructive.Cx.c2pi_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.c2pi_zero

/-- info: 'TDLean.Constructive.Cx.wNN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wNN

/-- info: 'TDLean.Constructive.Cx.wNN_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wNN_ge

/-- info: 'TDLean.Constructive.Cx.wNN_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wNN_lip

/-- info: 'TDLean.Constructive.Cx.wE_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wE_ge

/-- info: 'TDLean.Constructive.Cx.wbw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbw

/-- info: 'TDLean.Constructive.Cx.w_ερ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w_ερ

/-- info: 'TDLean.Constructive.Cx.w_he' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w_he

/-- info: 'TDLean.Constructive.Cx.wbq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wbq

/-- info: 'TDLean.Constructive.Cx.wpt_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpt_close

/-- info: 'TDLean.Constructive.Cx.abs_between' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_between

/-- info: 'TDLean.Constructive.Cx.wpt_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpt_in

/-- info: 'TDLean.Constructive.Cx.wpt_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpt_out

/-- info: 'TDLean.Constructive.Cx.wpt_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpt_edge

/-- info: 'TDLean.Constructive.Cx.wpt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wpt
