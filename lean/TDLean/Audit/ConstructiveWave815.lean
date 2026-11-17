/-
  TDLean.Audit.ConstructiveWave815 -- axiom guards for: the Θ bracket with the width of zero_free_unc (zWid, tl_zeta_zero, zcutT_upper_log, theta_bracket_log); follow-up 6e (c), log width

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaLog

/-! ### W815

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zWid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zWid

/-- info: 'TDLean.Constructive.Cx.tl_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_cert

/-- info: 'TDLean.Constructive.Cx.tl_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_nn

/-- info: 'TDLean.Constructive.Cx.tl_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_quarter

/-- info: 'TDLean.Constructive.Cx.tl_zeta_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tl_zeta_zero

/-- info: 'TDLean.Constructive.Cx.zcutT_upper_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcutT_upper_log

/-- info: 'TDLean.Constructive.Cx.theta_bracket_log' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.theta_bracket_log
