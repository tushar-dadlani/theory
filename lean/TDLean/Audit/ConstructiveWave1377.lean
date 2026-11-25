/-
  TDLean.Audit.ConstructiveWave1377 -- axiom guards for: W1377: stretched entire functions and good lines for entire data.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGoodLine4

/-! ### W1377: stretched entire functions and good lines for entire data

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.qscale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qscale

/-- info: 'TDLean.Constructive.Cx.qscale'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qscale'

/-- info: 'TDLean.Constructive.Cx.affDL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.affDL

/-- info: 'TDLean.Constructive.Cx.norm_ofR_mqL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofR_mqL

/-- info: 'TDLean.Constructive.Cx.ball_aff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball_aff

/-- info: 'TDLean.Constructive.Cx.Ent.aff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.aff

/-- info: 'TDLean.Constructive.Cx.bump_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bump_le

/-- info: 'TDLean.Constructive.Cx.ball0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ball0

/-- info: 'TDLean.Constructive.Cx.zr0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zr0

/-- info: 'TDLean.Constructive.Cx.ent_logd_line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ent_logd_line

