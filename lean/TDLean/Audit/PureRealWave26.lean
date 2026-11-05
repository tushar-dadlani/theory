/-
  TDLean.Audit.PureRealWave26 -- axiom guards for: E1: zeta on Re s >= 2 as the Dirichlet series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.Zeta2

/-! ### E1: zeta on Re s >= 2 as the Dirichlet series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.near_of_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.near_of_abs

/-- info: 'TDLean.PureReal.R.near_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.near_symm

/-- info: 'TDLean.PureReal.R.le_of_near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_of_near

/-- info: 'TDLean.PureReal.R.sub_le_of_le_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sub_le_of_le_add

/-- info: 'TDLean.PureReal.R.exp_neg_lnatP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_neg_lnatP

/-- info: 'TDLean.PureReal.R.exp_neg_le_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_neg_le_sq

/-- info: 'TDLean.PureReal.R.abs_prod_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_prod_re

/-- info: 'TDLean.PureReal.R.abs_prod_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_prod_im

/-- info: 'TDLean.PureReal.C.zt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zt

/-- info: 'TDLean.PureReal.C.zp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zp

/-- info: 'TDLean.PureReal.C.zt_re_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zt_re_abs

/-- info: 'TDLean.PureReal.C.zt_im_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zt_im_abs

/-- info: 'TDLean.PureReal.Q.tel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.tel

/-- info: 'TDLean.PureReal.R.tail_tel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.tail_tel

/-- info: 'TDLean.PureReal.R.tail_tel'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.tail_tel'

/-- info: 'TDLean.PureReal.le_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_split

/-- info: 'TDLean.PureReal.le_split1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.le_split1

/-- info: 'TDLean.PureReal.R.tel_near' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.tel_near

/-- info: 'TDLean.PureReal.R.telSeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.telSeq

/-- info: 'TDLean.PureReal.R.telSeq_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.telSeq_lo

/-- info: 'TDLean.PureReal.R.telSeq_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.telSeq_hi

/-- info: 'TDLean.PureReal.C.zeta2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta2

/-- info: 'TDLean.PureReal.C.widen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.widen

/-- info: 'TDLean.PureReal.C.lo_widen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lo_widen

/-- info: 'TDLean.PureReal.C.hi_widen' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hi_widen

/-- info: 'TDLean.PureReal.C.zeta2_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta2_box

/-- info: 'TDLean.PureReal.C.pbAdd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pbAdd

/-- info: 'TDLean.PureReal.C.pbZero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pbZero

/-- info: 'TDLean.PureReal.C.ofQ_add_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofQ_add_le

/-- info: 'TDLean.PureReal.C.add_ofQ_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_ofQ_le

/-- info: 'TDLean.PureReal.C.inPB_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inPB_add

/-- info: 'TDLean.PureReal.C.inPB_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.inPB_zero

/-- info: 'TDLean.PureReal.C.sumB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sumB

/-- info: 'TDLean.PureReal.C.zp_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zp_box
