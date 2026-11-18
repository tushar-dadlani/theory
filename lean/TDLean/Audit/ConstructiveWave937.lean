/-
  TDLean.Audit.ConstructiveWave937 -- axiom guards for: the pole term against the Paley–Wiener transform, no prime terms below log 2, line-integral positivity (wf_pole, wf_lam_zero, wf_LInt_re_nonneg); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilFourier

/-! ### W937

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wf_LInt_re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_LInt_re_nonneg

/-- info: 'TDLean.Constructive.Cx.PWL.im_x4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.im_x4

/-- info: 'TDLean.Constructive.Cx.wf_x4_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_x4_pos

/-- info: 'TDLean.Constructive.Cx.wf_ncI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_ncI

/-- info: 'TDLean.Constructive.Cx.PWL.im_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.im_zero

/-- info: 'TDLean.Constructive.Cx.PWL.re_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.re_mul

/-- info: 'TDLean.Constructive.Cx.wf_knotle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_knotle

/-- info: 'TDLean.Constructive.Cx.wf_sgnl0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_sgnl0

/-- info: 'TDLean.Constructive.Cx.wf_vm1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_vm1

/-- info: 'TDLean.Constructive.Cx.wf_pt0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_pt0

/-- info: 'TDLean.Constructive.Cx.wf_lam_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_lam_zero

/-- info: 'TDLean.Constructive.Cx.wf_w0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_w0

/-- info: 'TDLean.Constructive.Cx.wf_w1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_w1

/-- info: 'TDLean.Constructive.Cx.wf_sb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_sb

/-- info: 'TDLean.Constructive.Cx.wf_c2pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_c2pi

/-- info: 'TDLean.Constructive.Cx.wf_ee' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_ee

/-- info: 'TDLean.Constructive.Cx.wf_pole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_pole

/-- info: 'TDLean.Constructive.Cx.wf_invC_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_invC_nn

/-- info: 'TDLean.Constructive.Cx.wf_q4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_q4

/-- info: 'TDLean.Constructive.Cx.wf_kim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_kim

/-- info: 'TDLean.Constructive.Cx.wfI0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfI0

/-- info: 'TDLean.Constructive.Cx.wfJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfJ

/-- info: 'TDLean.Constructive.Cx.wf_I0_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_I0_nn

/-- info: 'TDLean.Constructive.Cx.wf_g_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_g_re

/-- info: 'TDLean.Constructive.Cx.wf_ws_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_ws_alg

/-- info: 'TDLean.Constructive.Cx.wf_pos_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_pos_k

/-- info: 'TDLean.Constructive.Cx.wf_ws_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_ws_lb

/-- info: 'TDLean.Constructive.Cx.wf_tq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_tq

/-- info: 'TDLean.Constructive.Cx.wf_step_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_step_alg

/-- info: 'TDLean.Constructive.Cx.wfA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wfA

/-- info: 'TDLean.Constructive.Cx.wf_two_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_two_re

/-- info: 'TDLean.Constructive.Cx.wf_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_tail

/-- info: 'TDLean.Constructive.Cx.wf_dLim_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_dLim_re_ge

/-- info: 'TDLean.Constructive.Cx.wf_psi_lb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wf_psi_lb
