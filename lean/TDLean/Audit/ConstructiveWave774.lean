/-
  TDLean.Audit.ConstructiveWave774 -- axiom guards for: A Rolle box lemma `N′ = N + 1` for a general function on one rectangle: the product of two functions
  holomorphic on a rectangle (`Cx.HoloR.mul`), the functionals `±Re`, `±Im` (`Cx.Fn1`), a segment bound
  (`Cx.seg_low`: if `φ(A/f) ≥ 1/(a+1)`, `φ(B/f) ≥ 1/(a+1)` and `‖f‖ ≥ 1/(c₀+1)` then the segment from `B` to
  `A` stays at norm `≥ 1/(c+1)`), and `Cx.rolle_box`: if `‖F‖ ≥ 1/(c₀+1)` on `∂r` and `F′/F` points outwards
  on the four sides (`Im ≤ −1/(E₀+1)` below, `Im ≥ 1/(E₀+1)` above, `Re ≤ −1/(E₀+1)` on the left,
  `Re ≥ 1/(E₀+1)` on the right) then `∮ F″/F′ = 2πi + ∮ F′/F`; `Cx.rolle_box_count`: `N′ = N + 1`.
  General `F`, one rectangle, hypotheses assumed on the whole boundary; no instance for `ξ` or `ζ` is built
  (the sign conditions are not verified on any rectangle here); Speiser's theorem is not proved; not progress
  on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRolleBox

/-! ### W774

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.convex_low2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.convex_low2

/-- info: 'TDLean.Constructive.Cx.bd_pr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bd_pr

/-- info: 'TDLean.Constructive.Cx.HoloR.mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HoloR.mul

/-- info: 'TDLean.Constructive.Cx.Fn1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Fn1

/-- info: 'TDLean.Constructive.Cx.fn_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fn_re

/-- info: 'TDLean.Constructive.Cx.fn_nre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fn_nre

/-- info: 'TDLean.Constructive.Cx.fn_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fn_im

/-- info: 'TDLean.Constructive.Cx.fn_nim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fn_nim

/-- info: 'TDLean.Constructive.Cx.sg_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sg_alg

/-- info: 'TDLean.Constructive.Cx.sg_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sg_end

/-- info: 'TDLean.Constructive.Cx.seg_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_low

/-- info: 'TDLean.Constructive.Cx.QdPt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.QdPt

/-- info: 'TDLean.Constructive.Cx.BdQd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.BdQd

/-- info: 'TDLean.Constructive.Cx.qd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_alg

/-- info: 'TDLean.Constructive.Cx.qd_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_pt

/-- info: 'TDLean.Constructive.Cx.q_sub_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_sub_low

/-- info: 'TDLean.Constructive.Cx.q_sub_lowN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_sub_lowN

/-- info: 'TDLean.Constructive.Cx.qd_hom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qd_hom

/-- info: 'TDLean.Constructive.Cx.rolle_box' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle_box

/-- info: 'TDLean.Constructive.Cx.rolle_box_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rolle_box_count
