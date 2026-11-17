/-
  TDLean.Audit.ConstructiveWave811 -- axiom guards for: finite zero certificates for ξ: closeB (Bool form of the Hurwitz dichotomy), ZData, zcertChk, and soundness zcert_sound: a passing certificate puts q in the lower cut of Θ; follow-up 6e (d), stages 1–3

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZCert

/-! ### W811

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.closeB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.closeB

/-- info: 'TDLean.Constructive.Cx.closeB_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.closeB_true

/-- info: 'TDLean.Constructive.Cx.closeB_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.closeB_false

/-- info: 'TDLean.Constructive.Cx.zc_db_ball' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_db_ball

/-- info: 'TDLean.Constructive.Cx.zc_center' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_center

/-- info: 'TDLean.Constructive.Cx.one_le_XB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_le_XB

/-- info: 'TDLean.Constructive.Cx.xiCB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiCB

/-- info: 'TDLean.Constructive.Cx.xiCB_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiCB_true

/-- info: 'TDLean.Constructive.Cx.xiCB_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiCB_false

/-- info: 'TDLean.Constructive.Cx.ZData' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZData

/-- info: 'TDLean.Constructive.Cx.zcertChk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcertChk

/-- info: 'TDLean.Constructive.Cx.zc_re_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_re_lo

/-- info: 'TDLean.Constructive.Cx.zcert_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcert_sound
