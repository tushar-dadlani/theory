/-
  TDLean.Audit.ConstructiveWave720 -- axiom guards for: sharp Turing sides 3, Poisson for the Blaschke-normalised model (W720).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxBlPoisson

/-! ### W720

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ns_ge_re2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_ge_re2

/-- info: 'TDLean.Constructive.Cx.rpw_mul2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpw_mul2

/-- info: 'TDLean.Constructive.Cx.bl_circle_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bl_circle_le

/-- info: 'TDLean.Constructive.Cx.re_g_sample' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_g_sample

/-- info: 'TDLean.Constructive.Cx.bl_poisson' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bl_poisson
