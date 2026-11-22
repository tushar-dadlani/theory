/-
  TDLean.Audit.ConstructiveWave1219 -- axiom guards for: the N-step cosine flow of Ξ converges to H_t at rate 1/N (dbZk_peval, dbZk_close, dbn_cos_id, dbn_cos_conv); Move 20 heat flow

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDBNId

/-! ### W1219

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dbZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZ

/-- info: 'TDLean.Constructive.Cx.dbZk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZk

/-- info: 'TDLean.Constructive.Cx.dbZk_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZk_succ

/-- info: 'TDLean.Constructive.Cx.dbZk_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZk_congr

/-- info: 'TDLean.Constructive.Cx.dbZk_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZk_add

/-- info: 'TDLean.Constructive.Cx.dbZk_cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZk_cmul

/-- info: 'TDLean.Constructive.Cx.dbZk_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZk_dsum

/-- info: 'TDLean.Constructive.Cx.dbZk_peval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZk_peval

/-- info: 'TDLean.Constructive.Cx.dbz_norm_dbI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_norm_dbI

/-- info: 'TDLean.Constructive.Cx.dbz_norm_dbIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_norm_dbIn

/-- info: 'TDLean.Constructive.Cx.dbz_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_pt

/-- info: 'TDLean.Constructive.Cx.dbz_half_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_half_le

/-- info: 'TDLean.Constructive.Cx.dbZk_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbZk_close

/-- info: 'TDLean.Constructive.Cx.dbz_dsum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_dsum_le

/-- info: 'TDLean.Constructive.Cx.dbz_dsum_mulr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_dsum_mulr

/-- info: 'TDLean.Constructive.Cx.dbzB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbzB

/-- info: 'TDLean.Constructive.Cx.dbz_B0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_B0

/-- info: 'TDLean.Constructive.Cx.dbz_Bsucc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_Bsucc

/-- info: 'TDLean.Constructive.Cx.dbz_Bbig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_Bbig

/-- info: 'TDLean.Constructive.Cx.dbz_binY' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_binY

/-- info: 'TDLean.Constructive.Cx.dbz_binom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_binom

/-- info: 'TDLean.Constructive.Cx.dbz_negpow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_negpow

/-- info: 'TDLean.Constructive.Cx.dbz_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_even

/-- info: 'TDLean.Constructive.Cx.dbz_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_step

/-- info: 'TDLean.Constructive.Cx.dbz_dbI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_dbI

/-- info: 'TDLean.Constructive.Cx.dbz_dbIn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_dbIn

/-- info: 'TDLean.Constructive.Cx.dbz_shift1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_shift1

/-- info: 'TDLean.Constructive.Cx.dbz_shift2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_shift2

/-- info: 'TDLean.Constructive.Cx.dbz_mono_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_mono_step

/-- info: 'TDLean.Constructive.Cx.dbz_tri' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_tri

/-- info: 'TDLean.Constructive.Cx.dbz_binfact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_binfact

/-- info: 'TDLean.Constructive.Cx.dbz_coef' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_coef

/-- info: 'TDLean.Constructive.Cx.dbz_sumTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_sumTo

/-- info: 'TDLean.Constructive.Cx.dbz_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_mono

/-- info: 'TDLean.Constructive.Cx.dbzP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbzP

/-- info: 'TDLean.Constructive.Cx.dbz_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_poly

/-- info: 'TDLean.Constructive.Cx.dbz_flowP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_flowP

/-- info: 'TDLean.Constructive.Cx.dbz_norm_cI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_norm_cI

/-- info: 'TDLean.Constructive.Cx.dbz_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_tail

/-- info: 'TDLean.Constructive.Cx.dbz_rad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbz_rad

/-- info: 'TDLean.Constructive.Cx.dbn_cos_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_cos_id

/-- info: 'TDLean.Constructive.Cx.dbn_cos_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbn_cos_conv
