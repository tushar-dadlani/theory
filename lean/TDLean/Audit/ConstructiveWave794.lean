/-
  TDLean.Audit.ConstructiveWave794 -- axiom guards for: the sign of Re ξ′/ξ far to the right (W794): `Re ψ(w) ≥ 1254/1000` for `Re w ≥ 4` at every height
  (`Cx.psi_re_far`, `Cx.psi_re_far4`; the block sums as a binary tree, `Cx.farB`), `|Re ζ′/ζ(s)| ≤ 33/10000` for
  `Re s ≥ 8` (`Cx.zetaD_re_far8`, `Cx.zetaD_im_far8`, `Cx.aZ_far8`, `Cx.zeta_logd_far8`), and with the
  logarithmic derivative of W776: `Xi w` is apart from `0` for `Re w ≥ 4` (`Cx.xi_far_apart`),
  `Re (Xid w / Xi w) ≥ 1/10` (`Cx.xi_far_logd`), `(1/10)·|Xi w|² ≤ Re (Xid w · conj (Xi w))`
  (`Cx.xi_far_sign`). Unconditional statements about the half-plane `Re s ≥ 8`, where ξ has no zeros for an
  elementary reason; nothing about the critical strip

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiFarPsi
import TDLean.Constructive.CxXiFarZeta
import TDLean.Constructive.CxXiFarSign

/-! ### W794

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.far_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_inv_le

/-- info: 'TDLean.Constructive.Cx.inv_re_ub1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_re_ub1

/-- info: 'TDLean.Constructive.Cx.farU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.farU

/-- info: 'TDLean.Constructive.Cx.farB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.farB

/-- info: 'TDLean.Constructive.Cx.farT_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.farT_re

/-- info: 'TDLean.Constructive.Cx.sumI_farB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumI_farB

/-- info: 'TDLean.Constructive.Cx.psiFarLow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiFarLow

/-- info: 'TDLean.Constructive.Cx.psi_re_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_re_far

/-- info: 'TDLean.Constructive.Cx.psiReOK_far4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiReOK_far4

/-- info: 'TDLean.Constructive.Cx.psiFarLow_far4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiFarLow_far4

/-- info: 'TDLean.Constructive.Cx.psi_re_far4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_re_far4

/-- info: 'TDLean.Constructive.Cx.far8_npow_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_npow_im

/-- info: 'TDLean.Constructive.Cx.far8_gterm_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_gterm_re

/-- info: 'TDLean.Constructive.Cx.far8_gterm_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_gterm_im

/-- info: 'TDLean.Constructive.Cx.far8_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_q

/-- info: 'TDLean.Constructive.Cx.far8_rpow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_rpow

/-- info: 'TDLean.Constructive.Cx.far8_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_term

/-- info: 'TDLean.Constructive.Cx.far8L2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8L2

/-- info: 'TDLean.Constructive.Cx.far8_lnat1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_lnat1

/-- info: 'TDLean.Constructive.Cx.far8_q_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_q_le

/-- info: 'TDLean.Constructive.Cx.far8_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_tail

/-- info: 'TDLean.Constructive.Cx.far8G' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8G

/-- info: 'TDLean.Constructive.Cx.far8B' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8B

/-- info: 'TDLean.Constructive.Cx.far8_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_sum

/-- info: 'TDLean.Constructive.Cx.far8_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_sum_le

/-- info: 'TDLean.Constructive.Cx.far8_dsum_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_dsum_re

/-- info: 'TDLean.Constructive.Cx.far8_dsum_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_dsum_im

/-- info: 'TDLean.Constructive.Cx.far8_abs_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_abs_near

/-- info: 'TDLean.Constructive.Cx.far8_inv4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_inv4

/-- info: 'TDLean.Constructive.Cx.zetaD_re_far8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD_re_far8

/-- info: 'TDLean.Constructive.Cx.zetaD_im_far8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaD_im_far8

/-- info: 'TDLean.Constructive.Cx.far8_zhalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_zhalf

/-- info: 'TDLean.Constructive.Cx.far8_zNc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_zNc

/-- info: 'TDLean.Constructive.Cx.far8_self_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_self_bd

/-- info: 'TDLean.Constructive.Cx.inv_norm_near32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_norm_near32

/-- info: 'TDLean.Constructive.Cx.aZ_far8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.aZ_far8

/-- info: 'TDLean.Constructive.Cx.far8_mul_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8_mul_re

/-- info: 'TDLean.Constructive.Cx.far8Z' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far8Z

/-- info: 'TDLean.Constructive.Cx.zeta_logd_far8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logd_far8

/-- info: 'TDLean.Constructive.Cx.far_apart_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_apart_mul

/-- info: 'TDLean.Constructive.Cx.far4_half_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far4_half_re

/-- info: 'TDLean.Constructive.Cx.far4_FD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far4_FD

/-- info: 'TDLean.Constructive.Cx.far4_shift_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far4_shift_re

/-- info: 'TDLean.Constructive.Cx.far4_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far4_double

/-- info: 'TDLean.Constructive.Cx.xi_far_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_far_apart

/-- info: 'TDLean.Constructive.Cx.far_inv_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_inv_re_nonneg

/-- info: 'TDLean.Constructive.Cx.far_div_conj_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_div_conj_alg

/-- info: 'TDLean.Constructive.Cx.far_div_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_div_conj

/-- info: 'TDLean.Constructive.Cx.xi_far_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_far_logd

/-- info: 'TDLean.Constructive.Cx.xi_far_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_far_sign
