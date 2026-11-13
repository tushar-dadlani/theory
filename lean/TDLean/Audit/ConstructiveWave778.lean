/-
  TDLean.Audit.ConstructiveWave778 -- axiom guards for: Certified lower bounds for `Re ψ` and `Im ψ` (`ψ = Γ′/Γ`) at moderate points: the recurrence
  `ψ(w) = ψ(w + N) − Σ_{k<N} 1/(w + k)` moves `w` to a point with large real part, where Stirling's series is
  sharp (`Cx.psi_far`, `Cx.psi_shift_far`); **`Re ψ(w) ≥ psiReLow`** (`Cx.psi_re_low`) and **`Im ψ(w) ≥ psiImLow`**
  (`Cx.psi_im_low`) under rational checks; instances `Re ψ ≥ −0.62` on `Re w = 1` (`Cx.psi_re_one`) and
  `Im ψ ≥ 1` for `¼ ≤ Re w ≤ 1`, `Im w = 103/4` (`Cx.psi_im_q`).
  Bounds for `Γ′/Γ` only: nothing here concerns the zeros of `ζ`; `RQ515` and `TQ515` of W775 are still
  hypotheses; not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDigammaLow

/-! ### W778

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.rk_im_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rk_im_of_sq

/-- info: 'TDLean.Constructive.Cx.rk_im_Yre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rk_im_Yre

/-- info: 'TDLean.Constructive.Cx.rhoA_im_bd_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA_im_bd_of

/-- info: 'TDLean.Constructive.Cx.rhoA_im_bd'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoA_im_bd'

/-- info: 'TDLean.Constructive.Cx.rhoS_sharp'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoS_sharp'

/-- info: 'TDLean.Constructive.Cx.rho_ratio_sharp'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho_ratio_sharp'

/-- info: 'TDLean.Constructive.Cx.far_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_box

/-- info: 'TDLean.Constructive.Cx.psi_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_far

/-- info: 'TDLean.Constructive.Cx.lg_re_low'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_re_low'

/-- info: 'TDLean.Constructive.Cx.dgl_qinv_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dgl_qinv_mul

/-- info: 'TDLean.Constructive.Cx.dgl_qinv_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dgl_qinv_nonneg

/-- info: 'TDLean.Constructive.Cx.rinv_le_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rinv_le_q

/-- info: 'TDLean.Constructive.Cx.q_le_rinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_le_rinv

/-- info: 'TDLean.Constructive.Cx.dgl_num_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dgl_num_pos

/-- info: 'TDLean.Constructive.Cx.dgl_sq_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dgl_sq_const

/-- info: 'TDLean.Constructive.Cx.inv_re_ub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_re_ub

/-- info: 'TDLean.Constructive.Cx.inv_im_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_im_lb

/-- info: 'TDLean.Constructive.Cx.psiU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiU

/-- info: 'TDLean.Constructive.Cx.psiSumU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiSumU

/-- info: 'TDLean.Constructive.Cx.psiV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiV

/-- info: 'TDLean.Constructive.Cx.psiSumV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiSumV

/-- info: 'TDLean.Constructive.Cx.shift_re_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_re_lo

/-- info: 'TDLean.Constructive.Cx.shift_re_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_re_hi

/-- info: 'TDLean.Constructive.Cx.shift_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shift_im

/-- info: 'TDLean.Constructive.Cx.sumI_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumI_re_le

/-- info: 'TDLean.Constructive.Cx.sumI_im_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sumI_im_ge

/-- info: 'TDLean.Constructive.Cx.psiFarOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiFarOK

/-- info: 'TDLean.Constructive.Cx.psi_shift_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_shift_far

/-- info: 'TDLean.Constructive.Cx.psiReOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiReOK

/-- info: 'TDLean.Constructive.Cx.psiReLow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiReLow

/-- info: 'TDLean.Constructive.Cx.psi_re_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_re_low

/-- info: 'TDLean.Constructive.Cx.im_sub_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_sub_near

/-- info: 'TDLean.Constructive.Cx.phDD_im_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phDD_im_nonneg

/-- info: 'TDLean.Constructive.Cx.psiImOK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiImOK

/-- info: 'TDLean.Constructive.Cx.psiImLow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiImLow

/-- info: 'TDLean.Constructive.Cx.psi_im_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_im_low

/-- info: 'TDLean.Constructive.Cx.psiReOK_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiReOK_one

/-- info: 'TDLean.Constructive.Cx.psiReLow_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiReLow_one

/-- info: 'TDLean.Constructive.Cx.psi_re_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_re_one

/-- info: 'TDLean.Constructive.Cx.psiImOK_q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiImOK_q

/-- info: 'TDLean.Constructive.Cx.psiImLow_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiImLow_q

/-- info: 'TDLean.Constructive.Cx.psi_im_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_im_q
