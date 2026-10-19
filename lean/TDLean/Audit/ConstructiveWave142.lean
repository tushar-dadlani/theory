/-
  TDLean.Audit.ConstructiveWave142 -- axiom guards for: Constructive ladder --
  series on a half-line and the exponential integral `∫_0^∞ e^{−cu} du = 1/c`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFE2

/-- info: 'TDLean.Constructive.R.rpos_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpos_respects

/-- info: 'TDLean.Constructive.R.rpos_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpos_nonneg

/-- info: 'TDLean.Constructive.R.le_rpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_rpos

/-- info: 'TDLean.Constructive.R.rpos_of_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpos_of_nonneg

/-- info: 'TDLean.Constructive.R.rpos_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpos_abs

/-- info: 'TDLean.Constructive.R.abs_abs_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_abs_sub

/-- info: 'TDLean.Constructive.R.rpos_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpos_lip

/-- info: 'TDLean.Constructive.Cx.locuc_rpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_rpos

/-- info: 'TDLean.Constructive.Cx.rpos_ge0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpos_ge0

/-- info: 'TDLean.Constructive.Cx.rpb_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpb_dbound

/-- info: 'TDLean.Constructive.Cx.rpb_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpb_at

/-- info: 'TDLean.Constructive.Cx.tsumR_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsumR_tail

/-- info: 'TDLean.Constructive.Cx.rdecay_tsumR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rdecay_tsumR

/-- info: 'TDLean.Constructive.Cx.locuc_tsumR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.locuc_tsumR

/-- info: 'TDLean.Constructive.Cx.thTc_rpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thTc_rpb

/-- info: 'TDLean.Constructive.Cx.thTc_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thTc_locuc

/-- info: 'TDLean.Constructive.Cx.Gv_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gv_locuc

/-- info: 'TDLean.Constructive.Cx.Gv_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gv_rdecay

/-- info: 'TDLean.Constructive.Cx.RPB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RPB

/-- info: 'TDLean.Constructive.Cx.tsumR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsumR

/-- info: 'TDLean.Constructive.Cx.Gv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Gv

/-- info: 'TDLean.Constructive.Cx.HInt_congr_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_congr_nonneg

/-- info: 'TDLean.Constructive.Cx.eL_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eL_respects

/-- info: 'TDLean.Constructive.Cx.eL_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eL_lip

/-- info: 'TDLean.Constructive.Cx.eL_locuc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eL_locuc

/-- info: 'TDLean.Constructive.Cx.eL_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eL_rdecay

/-- info: 'TDLean.Constructive.Cx.fe_expo_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_expo_alg

/-- info: 'TDLean.Constructive.Cx.fe_expo2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_expo2_alg

/-- info: 'TDLean.Constructive.Cx.fe_step5_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_step5_alg

/-- info: 'TDLean.Constructive.Cx.fe_tele_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_tele_alg

/-- info: 'TDLean.Constructive.Cx.fe_fin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fe_fin_alg

/-- info: 'TDLean.Constructive.Cx.cz_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cz_eqv

/-- info: 'TDLean.Constructive.Cx.hpiece_eL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hpiece_eL

/-- info: 'TDLean.Constructive.Cx.dsum_eL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_eL

/-- info: 'TDLean.Constructive.Cx.eL_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eL_zero

/-- info: 'TDLean.Constructive.Cx.HInt_eL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_eL

/-- info: 'TDLean.Constructive.Cx.apart_of_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart_of_re
