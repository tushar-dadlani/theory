/-
  TDLean.Audit.ConstructiveWave798 -- axiom guards for: one direction of Speiser's theorem at height ≥ 12, from the sign statement `XiSign` (W798), statements under
  hypotheses: under `XiSign`, `Re (ξ′·conj ξ) ≤ 0` left of the line (`Cx.sp_sign_left`, `Cx.sp_quot_left`);
  `Re 1/(w − 1/2) ≥ −1/72` (`Cx.sp_pole_re`); with the logarithmic derivative of ξ and the digamma bound,
  `2 Re ζ′/ζ(2w) ≤ −7/50` for `0 < Re w ≤ 1/4`, `|Im w| ≥ 6` where `ξ(w)` is apart from 0
  (`Cx.sp_zeta_logd_neg`), so `ζ′(2w) ≠ 0` there (`Cx.sp_zetaD_nozero`, `Cx.sp_zetaD_apart`); under RH `ξ(w)` is
  apart from 0 left of the line (`Cx.sp_xi_apart_left`); together `Cx.speiser12_of_sign`,
  `Cx.speiser12_apart_of_sign`: under `XiSign` and RH, `ζ′(s) ≠ 0` for `2/(j+1) ≤ Re s ≤ 1/2 − 1/(d+1)`,
  `|Im s| ≥ 12`. The converse is not proved, and neither hypothesis is proved; RH stays open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpeiserLeft
import TDLean.Constructive.CxSpeiser12

/-! ### W798

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.sp_isolate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sp_isolate

/-- info: 'TDLean.Constructive.R.sp_prod_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sp_prod_low

/-- info: 'TDLean.Constructive.Cx.sp_refl_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_refl_re

/-- info: 'TDLean.Constructive.Cx.sp_sign_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_sign_left

/-- info: 'TDLean.Constructive.Cx.sp_quot_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_quot_alg

/-- info: 'TDLean.Constructive.Cx.sp_quot_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_quot_nonpos

/-- info: 'TDLean.Constructive.Cx.sp_quot_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_quot_left

/-- info: 'TDLean.Constructive.Cx.sp_sq_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_sq_low

/-- info: 'TDLean.Constructive.Cx.sp_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_inv_le

/-- info: 'TDLean.Constructive.Cx.sp_pole_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_pole_re

/-- info: 'TDLean.Constructive.R.sp_const4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sp_const4

/-- info: 'TDLean.Constructive.R.sp_div_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sp_div_low

/-- info: 'TDLean.Constructive.Cx.sp_fd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_fd

/-- info: 'TDLean.Constructive.Cx.spQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spQ

/-- info: 'TDLean.Constructive.Cx.sp_zeta_logd_negD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_zeta_logd_negD

/-- info: 'TDLean.Constructive.Cx.sp_zeta_logd_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_zeta_logd_neg

/-- info: 'TDLean.Constructive.Cx.sp_zero_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_zero_alg

/-- info: 'TDLean.Constructive.Cx.sp_zetaD_nozeroD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_zetaD_nozeroD

/-- info: 'TDLean.Constructive.Cx.sp_zetaD_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_zetaD_nozero

/-- info: 'TDLean.Constructive.Cx.sp_apart_num' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_apart_num

/-- info: 'TDLean.Constructive.Cx.sp_apart_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_apart_bd

/-- info: 'TDLean.Constructive.Cx.sp_zetaD_apartD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_zetaD_apartD

/-- info: 'TDLean.Constructive.Cx.sp_zetaD_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_zetaD_apart

/-- info: 'TDLean.Constructive.Cx.sp_normSq_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_normSq_low

/-- info: 'TDLean.Constructive.Cx.sp_refl_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_refl_left

/-- info: 'TDLean.Constructive.Cx.sp_refl_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_refl_up

/-- info: 'TDLean.Constructive.Cx.sp_refl_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_refl_im

/-- info: 'TDLean.Constructive.Cx.sp_xi_apart_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_xi_apart_left

/-- info: 'TDLean.Constructive.Cx.sp_margin_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_margin_le

/-- info: 'TDLean.Constructive.Cx.speiser12_of_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.speiser12_of_sign

/-- info: 'TDLean.Constructive.Cx.speiser12_apart_of_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.speiser12_apart_of_sign
