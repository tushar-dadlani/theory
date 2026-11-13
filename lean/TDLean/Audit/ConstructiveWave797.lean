/-
  TDLean.Audit.ConstructiveWave797 -- axiom guards for: from the monotonicity forms to the sign of `Re (ξ′·conj ξ)` and to the zeros of ξ′ (W797), implications
  between statements equivalent to RH: real-variable tools `R.ms_deriv_ge`, `R.ms_deriv_nonneg` (forward
  difference quotients bound a derivative from below), `R.ms_exp_lin`, `R.ms_half`, `R.ms_nonpos`;
  `Cx.mono_sign : XiMono → XiSign`, `Cx.monoS_mono : XiMonoS → XiMono`; under `XiMonoS`: `Cx.monoS_sign`,
  `Cx.monoS_sign_bd`, `Cx.monoS_sign_gap` (`c·(Re w − 1/4)·|ξ(w)|² ≤ Re (ξ′(w)·conj ξ(w))` with an explicit `c`),
  `Cx.monoS_xid_nozero`, `Cx.monoS_xid_nozero_left` (no zero of ξ′ off the line) and `Cx.monoS_xid_online`
  (`ξ′(w) = 0` gives `Re w = 1/4`). `XiMono` and `XiMonoS` are hypotheses, not proved; RH stays open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMonoSignR
import TDLean.Constructive.CxMonoSign
import TDLean.Constructive.CxMonoXid

/-! ### W797

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.ms_cancel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ms_cancel

/-- info: 'TDLean.Constructive.R.ms_deriv_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ms_deriv_ge

/-- info: 'TDLean.Constructive.R.ms_deriv_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ms_deriv_nonneg

/-- info: 'TDLean.Constructive.R.ms_exp_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ms_exp_lin

/-- info: 'TDLean.Constructive.R.ms_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ms_half

/-- info: 'TDLean.Constructive.R.ms_half_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ms_half_nonneg

/-- info: 'TDLean.Constructive.R.ms_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ms_nonpos

/-- info: 'TDLean.Constructive.Cx.ms_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ms_step

/-- info: 'TDLean.Constructive.Cx.ms_half_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ms_half_step

/-- info: 'TDLean.Constructive.Cx.ms_invSucc_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ms_invSucc_pos

/-- info: 'TDLean.Constructive.Cx.mono_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_sign

/-- info: 'TDLean.Constructive.Cx.monoS_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoS_mono

/-- info: 'TDLean.Constructive.Cx.ms_kappa' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ms_kappa

/-- info: 'TDLean.Constructive.Cx.ms_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ms_lin

/-- info: 'TDLean.Constructive.Cx.ms_fwd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ms_fwd

/-- info: 'TDLean.Constructive.Cx.monoS_sign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoS_sign

/-- info: 'TDLean.Constructive.Cx.monoS_sign_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoS_sign_bd

/-- info: 'TDLean.Constructive.Cx.monoS_sign_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoS_sign_gap

/-- info: 'TDLean.Constructive.Cx.monoS_xid_nozero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoS_xid_nozero

/-- info: 'TDLean.Constructive.Cx.monoS_xid_nozero_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoS_xid_nozero_left

/-- info: 'TDLean.Constructive.Cx.monoS_xid_online' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.monoS_xid_online
