/-
  TDLean.Audit.PureRealWave136 -- axiom guards for: H96: CXi.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CXi

/-! ### H96: CXi

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.le_of_eq_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_of_eq_add

/-- info: 'TDLean.PureReal.C.sgn' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sgn

/-- info: 'TDLean.PureReal.C.sgn_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sgn_one

/-- info: 'TDLean.PureReal.C.sgn_mone' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sgn_mone

/-- info: 'TDLean.PureReal.C.sgn_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sgn_abs

/-- info: 'TDLean.PureReal.C.sgn_mul_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sgn_mul_abs

/-- info: 'TDLean.PureReal.C.rr_le1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_le1

/-- info: 'TDLean.PureReal.C.rr_end' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_end

/-- info: 'TDLean.PureReal.C.rr_one0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_one0

/-- info: 'TDLean.PureReal.C.Pth' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Pth

/-- info: 'TDLean.PureReal.C.one_minus_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.one_minus_le

/-- info: 'TDLean.PureReal.C.path_good' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.path_good

/-- info: 'TDLean.PureReal.C.absdiff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.absdiff

/-- info: 'TDLean.PureReal.C.rr_step_R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_step_R

/-- info: 'TDLean.PureReal.C.path_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.path_step

/-- info: 'TDLean.PureReal.C.approx_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.approx_facts

/-- info: 'TDLean.PureReal.C.start_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.start_one

/-- info: 'TDLean.PureReal.C.start_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.start_zero

/-- info: 'TDLean.PureReal.C.end_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.end_close

/-- info: 'TDLean.PureReal.C.cδ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cδ

/-- info: 'TDLean.PureReal.C.cδq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cδq

/-- info: 'TDLean.PureReal.C.cId' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cId

/-- info: 'TDLean.PureReal.C.strip_identity' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.strip_identity

/-- info: 'TDLean.PureReal.C.subz_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subz_algL

/-- info: 'TDLean.PureReal.C.subz_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.subz_algR

/-- info: 'TDLean.PureReal.C.eqv_of_sub_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eqv_of_sub_zero

/-- info: 'TDLean.PureReal.C.zeta_strip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_strip

/-- info: 'TDLean.PureReal.C.xi_sym_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_sym_algL

/-- info: 'TDLean.PureReal.C.xi_sym_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_sym_algR

/-- info: 'TDLean.PureReal.C.xi_sym_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_sym_alg

/-- info: 'TDLean.PureReal.C.xi_pol_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_pol_algL

/-- info: 'TDLean.PureReal.C.xi_pol_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_pol_algR

/-- info: 'TDLean.PureReal.C.xi_pol_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_pol_alg

/-- info: 'TDLean.PureReal.C.ldist_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ldist_algL

/-- info: 'TDLean.PureReal.C.ldist_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ldist_algR

/-- info: 'TDLean.PureReal.C.ldist_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ldist_alg

/-- info: 'TDLean.PureReal.C.Lz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lz

/-- info: 'TDLean.PureReal.C.Lz_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lz_respects

/-- info: 'TDLean.PureReal.C.Lz_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lz_symm

/-- info: 'TDLean.PureReal.C.Xi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Xi

/-- info: 'TDLean.PureReal.C.Xi_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Xi_respects

/-- info: 'TDLean.PureReal.C.Xi_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Xi_symm

/-- info: 'TDLean.PureReal.C.xi_hw_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_hw_algL

/-- info: 'TDLean.PureReal.C.xi_hw_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.xi_hw_algR

/-- info: 'TDLean.PureReal.C.Xi_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Xi_eq

/-- info: 'TDLean.PureReal.C.Xi_strip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Xi_strip

/-- info: 'TDLean.PureReal.C.cj_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_add

/-- info: 'TDLean.PureReal.C.cj_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_neg

/-- info: 'TDLean.PureReal.C.cj_ofR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_ofR

/-- info: 'TDLean.PureReal.C.cj_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_sub

/-- info: 'TDLean.PureReal.C.cj_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_norm

/-- info: 'TDLean.PureReal.C.cj_mulR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_mulR

/-- info: 'TDLean.PureReal.C.cj_Rmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_Rmul

/-- info: 'TDLean.PureReal.C.cj_dsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_dsum

/-- info: 'TDLean.PureReal.C.cj_lim_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_lim_algL

/-- info: 'TDLean.PureReal.C.cj_lim_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_lim_algR

/-- info: 'TDLean.PureReal.C.cj_lim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_lim

/-- info: 'TDLean.PureReal.C.cj_dLim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_dLim

/-- info: 'TDLean.PureReal.C.cj_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_mul

/-- info: 'TDLean.PureReal.C.cj_hpiece' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_hpiece

/-- info: 'TDLean.PureReal.C.cj_HInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_HInt

/-- info: 'TDLean.PureReal.C.cj_thT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_thT

/-- info: 'TDLean.PureReal.C.cj_Gv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_Gv

/-- info: 'TDLean.PureReal.C.cj_Iw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_Iw

/-- info: 'TDLean.PureReal.C.cj_hfw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_hfw

/-- info: 'TDLean.PureReal.C.cj_Lz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_Lz

/-- info: 'TDLean.PureReal.C.cj_Xi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cj_Xi

/-- info: 'TDLean.PureReal.C.eqv_zero_of_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eqv_zero_of_neg

/-- info: 'TDLean.PureReal.C.Xi_im_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Xi_im_zero

/-- info: 'TDLean.PureReal.C.wLine' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wLine

/-- info: 'TDLean.PureReal.C.wLine_conj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wLine_conj

/-- info: 'TDLean.PureReal.C.RXi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.RXi

/-- info: 'TDLean.PureReal.C.Xi_line' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Xi_line
