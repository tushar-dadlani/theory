/-
  TDLean.Audit.PureRealWave44 -- axiom guards for: H6: integrals over the boundary of a rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.RectInt

/-! ### H6: integrals over the boundary of a rectangle

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.sub_nonneg'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.sub_nonneg'

/-- info: 'TDLean.PureReal.R.pt_mem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.pt_mem

/-- info: 'TDLean.PureReal.R.IsIntegralOn_congr_on' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.IsIntegralOn_congr_on

/-- info: 'TDLean.PureReal.C.intI_congr_on' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_congr_on

/-- info: 'TDLean.PureReal.C.add2L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add2L

/-- info: 'TDLean.PureReal.C.add2R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add2R

/-- info: 'TDLean.PureReal.C.add2_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add2_alg

/-- info: 'TDLean.PureReal.C.neg2L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg2L

/-- info: 'TDLean.PureReal.C.neg2R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg2R

/-- info: 'TDLean.PureReal.C.neg2_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg2_alg

/-- info: 'TDLean.PureReal.C.mulIL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mulIL

/-- info: 'TDLean.PureReal.C.mulIR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mulIR

/-- info: 'TDLean.PureReal.C.mulI_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mulI_alg

/-- info: 'TDLean.PureReal.C.distrIL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.distrIL

/-- info: 'TDLean.PureReal.C.distrIR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.distrIR

/-- info: 'TDLean.PureReal.C.distrI_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.distrI_alg

/-- info: 'TDLean.PureReal.C.negIL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negIL

/-- info: 'TDLean.PureReal.C.negIR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negIR

/-- info: 'TDLean.PureReal.C.negI_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.negI_alg

/-- info: 'TDLean.PureReal.C.cxM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cxM

/-- info: 'TDLean.PureReal.C.n1_le_cxM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_le_cxM

/-- info: 'TDLean.PureReal.C.n1_mul_le_ofQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_mul_le_ofQ

/-- info: 'TDLean.PureReal.C.R.mul_le_mul_both' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.mul_le_mul_both

/-- info: 'TDLean.PureReal.C.n1_I_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_I_le

/-- info: 'TDLean.PureReal.C.n1_mul_I' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_mul_I

/-- info: 'TDLean.PureReal.C.uci_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_add

/-- info: 'TDLean.PureReal.C.uci_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uci_neg

/-- info: 'TDLean.PureReal.C.Rct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Rct

/-- info: 'TDLean.PureReal.C.Rct.In' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Rct.In

/-- info: 'TDLean.PureReal.C.Rct.Bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Rct.Bd

/-- info: 'TDLean.PureReal.C.UCS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.UCS

/-- info: 'TDLean.PureReal.C.UCS.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.UCS.mono

/-- info: 'TDLean.PureReal.C.hp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hp

/-- info: 'TDLean.PureReal.C.vp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp

/-- info: 'TDLean.PureReal.C.abs_self_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_self_sub

/-- info: 'TDLean.PureReal.C.add_zero_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_zero_r

/-- info: 'TDLean.PureReal.C.zero_add_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero_add_r

/-- info: 'TDLean.PureReal.C.n1_hp_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_hp_sub

/-- info: 'TDLean.PureReal.C.n1_vp_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_vp_sub

/-- info: 'TDLean.PureReal.C.Q.le_of_lt'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Q.le_of_lt'

/-- info: 'TDLean.PureReal.C.hp_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hp_in

/-- info: 'TDLean.PureReal.C.vp_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp_in

/-- info: 'TDLean.PureReal.C.hp_uci' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hp_uci

/-- info: 'TDLean.PureReal.C.vp_uci' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp_uci

/-- info: 'TDLean.PureReal.C.rint' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rint

/-- info: 'TDLean.PureReal.C.rint_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rint_congr

/-- info: 'TDLean.PureReal.C.add4L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add4L

/-- info: 'TDLean.PureReal.C.add4R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add4R

/-- info: 'TDLean.PureReal.C.add4_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add4_alg

/-- info: 'TDLean.PureReal.C.neg4L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg4L

/-- info: 'TDLean.PureReal.C.neg4R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg4R

/-- info: 'TDLean.PureReal.C.neg4_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.neg4_alg

/-- info: 'TDLean.PureReal.C.rint_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rint_add

/-- info: 'TDLean.PureReal.C.rint_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rint_neg

/-- info: 'TDLean.PureReal.C.Rct.left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Rct.left

/-- info: 'TDLean.PureReal.C.Rct.right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Rct.right

/-- info: 'TDLean.PureReal.C.Rct.down' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Rct.down

/-- info: 'TDLean.PureReal.C.Rct.up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Rct.up

/-- info: 'TDLean.PureReal.C.left_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.left_in

/-- info: 'TDLean.PureReal.C.right_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.right_in

/-- info: 'TDLean.PureReal.C.down_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.down_in

/-- info: 'TDLean.PureReal.C.up_in' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.up_in

/-- info: 'TDLean.PureReal.C.glueVL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.glueVL

/-- info: 'TDLean.PureReal.C.glueVR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.glueVR

/-- info: 'TDLean.PureReal.C.glueV_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.glueV_alg

/-- info: 'TDLean.PureReal.C.glueHL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.glueHL

/-- info: 'TDLean.PureReal.C.glueHR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.glueHR

/-- info: 'TDLean.PureReal.C.glueH_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.glueH_alg

/-- info: 'TDLean.PureReal.C.clamp_lo_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clamp_lo_eq

/-- info: 'TDLean.PureReal.C.clamp_hi_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clamp_hi_eq

/-- info: 'TDLean.PureReal.C.hside_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hside_split

/-- info: 'TDLean.PureReal.C.vside_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vside_split

/-- info: 'TDLean.PureReal.C.glueV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.glueV

/-- info: 'TDLean.PureReal.C.glueH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.glueH

/-- info: 'TDLean.PureReal.C.rint_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rint_bound

/-- info: 'TDLean.PureReal.C.aff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.aff

/-- info: 'TDLean.PureReal.C.hlf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hlf

/-- info: 'TDLean.PureReal.C.affP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affP

/-- info: 'TDLean.PureReal.C.aff_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.aff_respects

/-- info: 'TDLean.PureReal.C.affP_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affP_respects

/-- info: 'TDLean.PureReal.C.affPE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affPE

/-- info: 'TDLean.PureReal.C.affE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affE

/-- info: 'TDLean.PureReal.C.polyL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.polyL

/-- info: 'TDLean.PureReal.C.polyR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.polyR

/-- info: 'TDLean.PureReal.C.poly_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.poly_alg

/-- info: 'TDLean.PureReal.C.n1_hlf_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_hlf_le

/-- info: 'TDLean.PureReal.C.poly_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.poly_norm

/-- info: 'TDLean.PureReal.C.hasDerivRM_of_quad' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hasDerivRM_of_quad

/-- info: 'TDLean.PureReal.C.hsh_h' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hsh_h

/-- info: 'TDLean.PureReal.C.hsh_v' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hsh_v

/-- info: 'TDLean.PureReal.C.n1_Ih_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_Ih_le

/-- info: 'TDLean.PureReal.C.affH_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affH_deriv

/-- info: 'TDLean.PureReal.C.affV_deriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affV_deriv

/-- info: 'TDLean.PureReal.C.affsubL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affsubL

/-- info: 'TDLean.PureReal.C.affsubR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affsubR

/-- info: 'TDLean.PureReal.C.affsub_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affsub_alg

/-- info: 'TDLean.PureReal.C.aff_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.aff_sub

/-- info: 'TDLean.PureReal.C.lip_uci' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lip_uci

/-- info: 'TDLean.PureReal.C.n1_h_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_h_sub

/-- info: 'TDLean.PureReal.C.n1_v_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_v_sub

/-- info: 'TDLean.PureReal.C.affH_uci' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affH_uci

/-- info: 'TDLean.PureReal.C.affV_uci' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.affV_uci

/-- info: 'TDLean.PureReal.C.cornerL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cornerL

/-- info: 'TDLean.PureReal.C.cornerR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cornerR

/-- info: 'TDLean.PureReal.C.corner_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.corner_alg

/-- info: 'TDLean.PureReal.C.rint_aff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rint_aff
