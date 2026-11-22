/-
  TDLean.Audit.ConstructiveWave1274 -- axiom guards for: RH ⇔ the weighted mean square of q is bounded (rh_iff_window_L2w); Move 20

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWinL2E

/-! ### W1274

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.q2Ew' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2Ew

/-- info: 'TDLean.Constructive.Cx.q2Ew_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2Ew_loc

/-- info: 'TDLean.Constructive.Cx.q2Ew_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q2Ew_re

/-- info: 'TDLean.Constructive.Cx.L2wInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.L2wInt

/-- info: 'TDLean.Constructive.Cx.L2wBd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.L2wBd

/-- info: 'TDLean.Constructive.Cx.wl_mF_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_mF_nonneg

/-- info: 'TDLean.Constructive.Cx.wl_mF_rdecay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_mF_rdecay

/-- info: 'TDLean.Constructive.Cx.wl_eint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_eint

/-- info: 'TDLean.Constructive.Cx.wl_exp_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_exp_anti

/-- info: 'TDLean.Constructive.Cx.wl_A_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_A_mono

/-- info: 'TDLean.Constructive.Cx.wl_A_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_A_split

/-- info: 'TDLean.Constructive.Cx.wl_mq_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_mq_mono

/-- info: 'TDLean.Constructive.Cx.wl_qsl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_qsl

/-- info: 'TDLean.Constructive.Cx.wl_dq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wl_dq

/-- info: 'TDLean.Constructive.Cx.L2w_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.L2w_rh

/-- info: 'TDLean.Constructive.Cx.rh_L2w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_L2w

/-- info: 'TDLean.Constructive.Cx.rh_iff_window_L2w' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_window_L2w
