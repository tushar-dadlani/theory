/-
  TDLean.Audit.ConstructiveWave824 -- axiom guards for: the inverse transform of the test weight: ∫ h(x+i)e^{iux} dx = 2π g(u)e^u for the cubic B-spline g (spline_ft); Move 7 stage 2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSplineFT

/-! ### W824

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.sp_T2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_T2

/-- info: 'TDLean.Constructive.Cx.sp_V' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_V

/-- info: 'TDLean.Constructive.Cx.sp_X' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_X

/-- info: 'TDLean.Constructive.Cx.sp_I1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_I1

/-- info: 'TDLean.Constructive.Cx.sp_I2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_I2

/-- info: 'TDLean.Constructive.Cx.tdecay_add'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tdecay_add'

/-- info: 'TDLean.Constructive.Cx.LInt_add'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LInt_add'

/-- info: 'TDLean.Constructive.Cx.eIm_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eIm_exp

/-- info: 'TDLean.Constructive.Cx.sp_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_shift

/-- info: 'TDLean.Constructive.Cx.eIm_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eIm_resp

/-- info: 'TDLean.Constructive.Cx.hLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hLine

/-- info: 'TDLean.Constructive.Cx.comb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.comb

/-- info: 'TDLean.Constructive.Cx.sp_line_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_line_far

/-- info: 'TDLean.Constructive.Cx.sp_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_S

/-- info: 'TDLean.Constructive.Cx.sp_ab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_ab

/-- info: 'TDLean.Constructive.Cx.sp_x1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_x1

/-- info: 'TDLean.Constructive.Cx.sp_x2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_x2

/-- info: 'TDLean.Constructive.Cx.sp_x3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_x3

/-- info: 'TDLean.Constructive.Cx.sp_x4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_x4

/-- info: 'TDLean.Constructive.Cx.sp_t1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_t1

/-- info: 'TDLean.Constructive.Cx.sp_fin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_fin

/-- info: 'TDLean.Constructive.Cx.sp_point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_point

/-- info: 'TDLean.Constructive.Cx.mneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mneg

/-- info: 'TDLean.Constructive.Cx.mneg_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mneg_pos

/-- info: 'TDLean.Constructive.Cx.mneg_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mneg_neg

/-- info: 'TDLean.Constructive.Cx.k4V_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4V_resp

/-- info: 'TDLean.Constructive.Cx.k4V_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4V_zero

/-- info: 'TDLean.Constructive.Cx.J_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.J_val

/-- info: 'TDLean.Constructive.Cx.tm13' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm13

/-- info: 'TDLean.Constructive.Cx.spCub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spCub

/-- info: 'TDLean.Constructive.Cx.gSum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSum

/-- info: 'TDLean.Constructive.Cx.sp_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sp_sum

/-- info: 'TDLean.Constructive.Cx.gSpl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gSpl

/-- info: 'TDLean.Constructive.Cx.k4V_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.k4V_real

/-- info: 'TDLean.Constructive.Cx.abs_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_shift

/-- info: 'TDLean.Constructive.Cx.hY1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hY1

/-- info: 'TDLean.Constructive.Cx.hF1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hF1

/-- info: 'TDLean.Constructive.Cx.qa1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qa1

/-- info: 'TDLean.Constructive.Cx.qam1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qam1

/-- info: 'TDLean.Constructive.Cx.qa2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qa2

/-- info: 'TDLean.Constructive.Cx.qam2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qam2

/-- info: 'TDLean.Constructive.Cx.hm0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hm0

/-- info: 'TDLean.Constructive.Cx.spline_ft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spline_ft
