/-
  TDLean.Audit.ConstructiveWave334 -- axiom guards for: Constructive ladder -- W334: EF10c, Landau's lemma for a monic polynomial.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyLogd

/-! ### Constructive ladder -- W334: EF10c, Landau's lemma for a monic polynomial

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.far_samples' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_samples

/-- info: 'TDLean.Constructive.Cx.wsumL_filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsumL_filter

/-- info: 'TDLean.Constructive.Cx.near_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.near_logd

/-- info: 'TDLean.Constructive.Cx.far_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.far_eq

/-- info: 'TDLean.Constructive.Cx.wsum_fLk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wsum_fLk

/-- info: 'TDLean.Constructive.Cx.poly_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_logd
