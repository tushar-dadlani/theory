/-
  TDLean.Audit.ConstructiveWave622 -- axiom guards for: the argument of zeta on the right edge is exponentially small (W622).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxArgSmall

/-! ### the argument of zeta on the right edge is exponentially small (W622)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.arg_near_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg_near_one

/-- info: 'TDLean.Constructive.Cx.rpow1_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpow1_half

/-- info: 'TDLean.Constructive.Cx.rpowNeg_two_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpowNeg_two_pow

/-- info: 'TDLean.Constructive.Cx.zNc_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zNc_mono

/-- info: 'TDLean.Constructive.Cx.zNc_le_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zNc_le_pow

/-- info: 'TDLean.Constructive.Cx.two_pow_inv_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.two_pow_inv_half

/-- info: 'TDLean.Constructive.Cx.zlogR_im_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zlogR_im_small

