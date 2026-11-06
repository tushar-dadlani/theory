/-
  TDLean.Audit.PureRealWave103 -- axiom guards for: H63: CGaussShift.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGaussShift

/-! ### H63: CGaussShift

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.add_nonneg2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.add_nonneg2

/-- info: 'TDLean.PureReal.C.gdiff_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gdiff_algL

/-- info: 'TDLean.PureReal.C.gdiff_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gdiff_algR

/-- info: 'TDLean.PureReal.C.gdiff_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gdiff_alg

/-- info: 'TDLean.PureReal.C.rsideb_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rsideb_algL

/-- info: 'TDLean.PureReal.C.rsideb_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rsideb_algR

/-- info: 'TDLean.PureReal.C.rsideb_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rsideb_alg

/-- info: 'TDLean.PureReal.C.subzero_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subzero_algL

/-- info: 'TDLean.PureReal.C.subzero_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subzero_algR

/-- info: 'TDLean.PureReal.C.subzero_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subzero_alg

/-- info: 'TDLean.PureReal.C.finb_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.finb_algL

/-- info: 'TDLean.PureReal.C.finb_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.finb_algR

/-- info: 'TDLean.PureReal.C.finb_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.finb_alg

/-- info: 'TDLean.PureReal.C.gF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gF

/-- info: 'TDLean.PureReal.C.gF_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gF_respects

/-- info: 'TDLean.PureReal.C.gLip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gLip

/-- info: 'TDLean.PureReal.C.mul3g_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul3g_c

/-- info: 'TDLean.PureReal.C.two_X_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_X_le

/-- info: 'TDLean.PureReal.C.gF_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gF_lip

/-- info: 'TDLean.PureReal.C.negmq_lt_mq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negmq_lt_mq

/-- info: 'TDLean.PureReal.C.rG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rG

/-- info: 'TDLean.PureReal.C.rG_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rG_norm

/-- info: 'TDLean.PureReal.C.rG_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rG_bd

/-- info: 'TDLean.PureReal.C.gF_ucs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gF_ucs

/-- info: 'TDLean.PureReal.C.gF_holo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gF_holo

/-- info: 'TDLean.PureReal.C.rint_side_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rint_side_alg

/-- info: 'TDLean.PureReal.C.gauss_rect' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gauss_rect

/-- info: 'TDLean.PureReal.C.gF_re_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gF_re_eqv

/-- info: 'TDLean.PureReal.C.gF_norm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gF_norm_le

/-- info: 'TDLean.PureReal.C.vert_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vert_bound

/-- info: 'TDLean.PureReal.C.gHl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gHl

/-- info: 'TDLean.PureReal.C.gHl_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gHl_locuc

/-- info: 'TDLean.PureReal.C.a_le_A' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.a_le_A

/-- info: 'TDLean.PureReal.C.sq_ge_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sq_ge_abs

/-- info: 'TDLean.PureReal.C.gHK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gHK

/-- info: 'TDLean.PureReal.C.gHl_tdecay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gHl_tdecay

/-- info: 'TDLean.PureReal.C.vexp_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vexp_small

/-- info: 'TDLean.PureReal.C.sq_ge_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sq_ge_succ

/-- info: 'TDLean.PureReal.C.gE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gE

/-- info: 'TDLean.PureReal.C.mul3b_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul3b_c

/-- info: 'TDLean.PureReal.C.vside_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vside_c

/-- info: 'TDLean.PureReal.C.vside' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vside

/-- info: 'TDLean.PureReal.C.fin_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.fin_alg

/-- info: 'TDLean.PureReal.C.b_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.b_abs

/-- info: 'TDLean.PureReal.C.gshift_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gshift_err

/-- info: 'TDLean.PureReal.C.gauss_shift' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gauss_shift
