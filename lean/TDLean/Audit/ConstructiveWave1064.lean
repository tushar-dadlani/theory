/-
  TDLean.Audit.ConstructiveWave1064 -- axiom guards for: lower bounds for ξ off the strip and near the real axis (la_*); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiRHA

/-! ### W1064

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.la_far_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_far_le

/-- info: 'TDLean.Constructive.Cx.la_far_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_far_ge

/-- info: 'TDLean.Constructive.Cx.la_far_ile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_far_ile

/-- info: 'TDLean.Constructive.Cx.la_far_ige' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_far_ige

/-- info: 'TDLean.Constructive.Cx.la_off_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_off_le

/-- info: 'TDLean.Constructive.Cx.la_off_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_off_ge

/-- info: 'TDLean.Constructive.Cx.la_low_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_low_off

/-- info: 'TDLean.Constructive.Cx.la_low_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_low_mono

/-- info: 'TDLean.Constructive.Cx.la_low_strip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.la_low_strip
