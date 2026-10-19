/-
  TDLean.Audit.ConstructiveWave138 -- axiom guards for: Constructive ladder --
  Poisson summation for the Gaussian.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPoisson4

/-! ### Constructive ladder -- Poisson summation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gPer_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPer_zero

/-- info: 'TDLean.Constructive.Cx.gPer_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPer_per

/-- info: 'TDLean.Constructive.Cx.pois_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pois_alg

/-- info: 'TDLean.Constructive.Cx.poisson' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poisson
