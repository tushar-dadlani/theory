/-
  TDLean.Audit.ConstructiveWave771 -- axiom guards for: Speiser's identity on the critical line: `Ξ_P(w) = π^{−w}Γ(w)ζ(2w)` is real at `w = ¼ + it/2`
  (`Cx.XiP_line_im`, from `ξ = 2w(w − ½)·Ξ_P`, `ξ` real on the line, and `2w(w − ½) = −(1/8 + t²/2)`), its
  derivative is purely imaginary there (`Cx.XiPD_line_re`), hence `Re (−log π + ψ(w) + 2ζ′/ζ(2w)) = 0`
  (`Cx.speiser_line`) and `2·Re ζ′/ζ(½ + it) = log π − Re ψ(¼ + it/2)` (`Cx.speiser_line_id`) wherever
  `ζ(½ + it)` is apart from `0` (a hypothesis). An identity on the line only; the sign of `Re ζ′/ζ` is not
  decided here; Speiser's theorem is not proved; not progress on the Riemann hypothesis

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSpeiserLine

/-! ### W771

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.eqv_zero_of_mul_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_zero_of_mul_apart

/-- info: 'TDLean.Constructive.R.sp_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sp_alg

/-- info: 'TDLean.Constructive.R.sp_alg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.sp_alg2

/-- info: 'TDLean.Constructive.Cx.im_zero_of_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_zero_of_mul

/-- info: 'TDLean.Constructive.Cx.im_zero_of_mul_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_zero_of_mul_one

/-- info: 'TDLean.Constructive.Cx.re_mul_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_mul_zero

/-- info: 'TDLean.Constructive.Cx.norm_le_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_le_bd

/-- info: 'TDLean.Constructive.Cx.linP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.linP

/-- info: 'TDLean.Constructive.Cx.linP_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.linP_im

/-- info: 'TDLean.Constructive.Cx.linP_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.linP_re

/-- info: 'TDLean.Constructive.Cx.linP_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.linP_low

/-- info: 'TDLean.Constructive.Cx.wLine_FD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wLine_FD

/-- info: 'TDLean.Constructive.Cx.line_FD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_FD

/-- info: 'TDLean.Constructive.Cx.line_FD_sh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.line_FD_sh

/-- info: 'TDLean.Constructive.Cx.XiP_line_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiP_line_im

/-- info: 'TDLean.Constructive.Cx.XiPD_line_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.XiPD_line_re

/-- info: 'TDLean.Constructive.Cx.speiser_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.speiser_line

/-- info: 'TDLean.Constructive.Cx.speiser_line_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.speiser_line_id
