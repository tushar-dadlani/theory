/-
  TDLean.Audit.ConstructiveWave789 -- axiom guards for: ξ on vertical strips at every height, from above (W789): `‖I(w)‖ ≤ 8·K(X)` for `|Re w| ≤ X` at
  every height (`Cx.Iw_strip`), `‖Λ₀(w)‖ ≤ C(X)` (`Cx.Lz_strip`), `‖ξ(w)‖ ≤ 2(X+k)(X+k+1)·C(X) + 1` for
  `|Re w| ≤ X`, `|Im w| ≤ k` (`Cx.xi_strip_norm`), and `|ξ(w)|² ≤ e^{4k + B(X)}` there (`Cx.xi_strip_upE`,
  `Cx.xi_strip_up`; `xiUpA = 4`, `xiUpB X = 4X + 4C(X) + 6`). An unconditional upper bound (exponential type in
  the height); it says nothing about zeros

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxXiGrowUp

/-! ### W789

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.imP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.imP

/-- info: 'TDLean.Constructive.Cx.re_im_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_im_split

/-- info: 'TDLean.Constructive.Cx.norm_exp_imP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_exp_imP

/-- info: 'TDLean.Constructive.Cx.iwS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.iwS

/-- info: 'TDLean.Constructive.Cx.Iw_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Iw_strip

/-- info: 'TDLean.Constructive.Cx.abs_re_hfw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_re_hfw

/-- info: 'TDLean.Constructive.Cx.lzS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lzS

/-- info: 'TDLean.Constructive.Cx.Lz_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lz_strip

/-- info: 'TDLean.Constructive.Cx.xiNB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiNB

/-- info: 'TDLean.Constructive.Cx.xi_strip_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_strip_norm

/-- info: 'TDLean.Constructive.Cx.mq_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_le_exp

/-- info: 'TDLean.Constructive.Cx.mq_mul_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mq_mul_le_exp

/-- info: 'TDLean.Constructive.Cx.xiNB_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiNB_le

/-- info: 'TDLean.Constructive.Cx.xiUpA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiUpA

/-- info: 'TDLean.Constructive.Cx.xiUpB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiUpB

/-- info: 'TDLean.Constructive.Cx.xi_strip_upE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_strip_upE

/-- info: 'TDLean.Constructive.Cx.xi_strip_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xi_strip_up
