/-
  TDLean.Audit.ConstructiveWave796 -- axiom guards for: the Riemann hypothesis implies the monotonicity of |ξ| to the right of the critical line, and RH ⇔ `XiMono`
  (W796), consequences of RH and a reformulation: the statements `Cx.XiMonoS` (monotonicity with an exponential
  rate) and `Cx.XiSign` (`Re (ξ′·conj ξ) ≥ 0` for `Re w ≥ 1/4`) are stated (`CxMonoSDef`); the quotient
  `ξ(z − γ)/ξ(z)` on a strip `1/4 + γ/2 ≤ Re z ≤ X` (`Cx.RmStrip`, `Cx.rm_strip`, `Cx.rm_F`): modulus 1 on the
  left line by the functional equation (`Cx.rm_left_eq`, unconditional), at most 1 on the right line by the
  far-right monotonicity (`Cx.rm_right_le`, `Cx.rm_right_leS`, unconditional); under RH it is holomorphic and of
  exponential type (`Cx.rm_F_holo`, `Cx.rm_F_grow`), so the strip principle and the three-lines theorem give
  `Cx.rm_F_le_one`, `Cx.rm_F_rate`, `Cx.rm_mono_strip`, `Cx.rm_monoS_strip`; hence
  `Cx.rh_mono : RiemannHypothesis → XiMono`, `Cx.rh_monoS : RiemannHypothesis → XiMonoS` and
  `Cx.rh_iff_mono : RiemannHypothesis ↔ XiMono`. Neither side of the equivalence is proved; RH stays open

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMonoSDef
import TDLean.Constructive.CxMonoQuot
import TDLean.Constructive.CxMonoRH

/-! ### W796

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.XiMonoS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiMonoS

/-- info: 'TDLean.Constructive.Cx.XiSign' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiSign

/-- info: 'TDLean.Constructive.Cx.RmStrip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.RmStrip

/-- info: 'TDLean.Constructive.Cx.rm_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_strip

/-- info: 'TDLean.Constructive.Cx.rm_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_c

/-- info: 'TDLean.Constructive.Cx.rm_c_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_c_resp

/-- info: 'TDLean.Constructive.Cx.rm_c_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_c_fix

/-- info: 'TDLean.Constructive.Cx.rm_norm_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_norm_low

/-- info: 'TDLean.Constructive.Cx.rm_quot_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_quot_le

/-- info: 'TDLean.Constructive.Cx.rm_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_low

/-- info: 'TDLean.Constructive.Cx.rm_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_K

/-- info: 'TDLean.Constructive.Cx.rm_ap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_ap

/-- info: 'TDLean.Constructive.Cx.rm_F' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F

/-- info: 'TDLean.Constructive.Cx.rm_F_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_resp

/-- info: 'TDLean.Constructive.Cx.rm_F_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_eq

/-- info: 'TDLean.Constructive.Cx.rm_F_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_mul

/-- info: 'TDLean.Constructive.Cx.rm_F_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_bd

/-- info: 'TDLean.Constructive.Cx.rm_F_bd1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_bd1

/-- info: 'TDLean.Constructive.Cx.rm_inv_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_inv_le

/-- info: 'TDLean.Constructive.Cx.rm_unquot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_unquot

/-- info: 'TDLean.Constructive.Cx.rm_F_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_holo

/-- info: 'TDLean.Constructive.Cx.rm_farle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_farle

/-- info: 'TDLean.Constructive.Cx.rm_far4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_far4

/-- info: 'TDLean.Constructive.Cx.rm_shift_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_shift_pt

/-- info: 'TDLean.Constructive.Cx.rm_left_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_left_eq

/-- info: 'TDLean.Constructive.Cx.rm_right_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_right_le

/-- info: 'TDLean.Constructive.Cx.rm_right_leS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_right_leS

/-- info: 'TDLean.Constructive.Cx.rm_F_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_left

/-- info: 'TDLean.Constructive.Cx.rm_F_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_right

/-- info: 'TDLean.Constructive.Cx.rm_F_rightS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_rightS

/-- info: 'TDLean.Constructive.Cx.rm_F_grow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_grow

/-- info: 'TDLean.Constructive.Cx.rm_F_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_le_one

/-- info: 'TDLean.Constructive.Cx.rm_F_rate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_F_rate

/-- info: 'TDLean.Constructive.Cx.rm_mono_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_mono_strip

/-- info: 'TDLean.Constructive.Cx.rm_monoS_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rm_monoS_strip

/-- info: 'TDLean.Constructive.Cx.rh_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_mono

/-- info: 'TDLean.Constructive.Cx.rh_monoS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_monoS

/-- info: 'TDLean.Constructive.Cx.rh_iff_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_mono
