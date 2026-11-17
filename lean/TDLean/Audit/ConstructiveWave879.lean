/-
  TDLean.Audit.ConstructiveWave879 -- axiom guards for: RH implies Weil positivity for the test weight (rh_windW_pos, rh_weil_nonneg); Move 7 stage 4

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilRHMain

/-! ### W879

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.perim_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.perim_le

/-- info: 'TDLean.Constructive.Cx.err_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.err_q

/-- info: 'TDLean.Constructive.Cx.err_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.err_le

/-- info: 'TDLean.Constructive.Cx.im_ge_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_ge_sub

/-- info: 'TDLean.Constructive.Cx.cnt_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cnt_q

/-- info: 'TDLean.Constructive.Cx.count_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.count_le

/-- info: 'TDLean.Constructive.Cx.EWr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EWr

/-- info: 'TDLean.Constructive.Cx.EWr_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.EWr_ge

/-- info: 'TDLean.Constructive.Cx.kkW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kkW

/-- info: 'TDLean.Constructive.Cx.kkW_q' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kkW_q

/-- info: 'TDLean.Constructive.Cx.inv_succ_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_succ_lt

/-- info: 'TDLean.Constructive.Cx.neg_half_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.neg_half_eqv

/-- info: 'TDLean.Constructive.Cx.rh_windW_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_windW_small

/-- info: 'TDLean.Constructive.Cx.rh_windW_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_windW_pos

/-- info: 'TDLean.Constructive.Cx.im_2cI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_2cI

/-- info: 'TDLean.Constructive.Cx.half_nonnegW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_nonnegW

/-- info: 'TDLean.Constructive.Cx.weil_nonneg_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_nonneg_of

/-- info: 'TDLean.Constructive.Cx.rh_weil_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_weil_nonneg
