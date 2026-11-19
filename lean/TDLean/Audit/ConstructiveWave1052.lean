/-
  TDLean.Audit.ConstructiveWave1052 -- axiom guards for: Li coefficients as the binomial transform of the Taylor coefficients of ξ′/ξ at s = 1 (li_match); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiMatch

/-! ### W1052

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mSh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mSh

/-- info: 'TDLean.Constructive.Cx.mzT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mzT

/-- info: 'TDLean.Constructive.Cx.mG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG

/-- info: 'TDLean.Constructive.Cx.mT_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mT_cons

/-- info: 'TDLean.Constructive.Cx.mG_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_zero

/-- info: 'TDLean.Constructive.Cx.mG_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_succ

/-- info: 'TDLean.Constructive.Cx.mG_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_congr

/-- info: 'TDLean.Constructive.Cx.mG_congr'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_congr'

/-- info: 'TDLean.Constructive.Cx.mG_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_lin

/-- info: 'TDLean.Constructive.Cx.mzB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mzB

/-- info: 'TDLean.Constructive.Cx.mq_bin_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_bin_add

/-- info: 'TDLean.Constructive.Cx.mB_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mB_rec

/-- info: 'TDLean.Constructive.Cx.mG_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_rec

/-- info: 'TDLean.Constructive.Cx.mG_bin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_bin

/-- info: 'TDLean.Constructive.Cx.cPhi_mG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cPhi_mG

/-- info: 'TDLean.Constructive.Cx.mOne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mOne

/-- info: 'TDLean.Constructive.Cx.cumsum_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cumsum_conv

/-- info: 'TDLean.Constructive.Cx.conv_cumsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_cumsum

/-- info: 'TDLean.Constructive.Cx.conv_succ_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_succ_split

/-- info: 'TDLean.Constructive.Cx.conv_zero_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_zero_val

/-- info: 'TDLean.Constructive.Cx.mG_conv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_conv

/-- info: 'TDLean.Constructive.Cx.mR2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mR2

/-- info: 'TDLean.Constructive.Cx.conv_R2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_R2

/-- info: 'TDLean.Constructive.Cx.mG_R2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mG_R2

/-- info: 'TDLean.Constructive.Cx.conv_shift2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_shift2

/-- info: 'TDLean.Constructive.Cx.bin_absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bin_absorb

/-- info: 'TDLean.Constructive.Cx.mq_absorb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_absorb

/-- info: 'TDLean.Constructive.Cx.match_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.match_deriv

/-- info: 'TDLean.Constructive.Cx.li_match' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.li_match
