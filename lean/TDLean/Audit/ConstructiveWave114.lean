/-
  TDLean.Audit.ConstructiveWave114 -- axiom guards for: Constructive ladder --
  convergence of the integral of (theta(u) - u)/u^2.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanConv

/-! ### Constructive ladder -- `∫ (θ(u) − u)/u² du` converges

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.norm_le_c2pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_le_c2pi

/-- info: 'TDLean.Constructive.Cx.rhs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhs_le

/-- info: 'TDLean.Constructive.Cx.holo_gH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_gH

/-- info: 'TDLean.Constructive.Cx.tsum_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_close

/-- info: 'TDLean.Constructive.Cx.tsum_cauchy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tsum_cauchy
