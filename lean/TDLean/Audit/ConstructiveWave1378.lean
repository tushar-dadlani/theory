/-
  TDLean.Audit.ConstructiveWave1378 -- axiom guards for: W1378: good lines for Lambda(s, chi).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGoodLine5

/-! ### W1378: good lines for Lambda(s, chi)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ofR_mul_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofR_mul_c

/-- info: 'TDLean.Constructive.Cx.scale_c' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.scale_c

/-- info: 'TDLean.Constructive.Cx.logd_unscale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logd_unscale

/-- info: 'TDLean.Constructive.Cx.lam_good_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_good_line

/-- info: 'TDLean.Constructive.Cx.lamO_good_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamO_good_line

