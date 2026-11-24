/-
  TDLean.Audit.ConstructiveWave1337 -- axiom guards for: W1337: twisted Poisson summation for the Gaussian, sum e^{-pi x (n+a)^2} = A sum e(ma) e^{-pi m^2/x} (poissonT); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTwP3

/-! ### W1337: twisted Poisson summation for the Gaussian, sum e^{-pi x (n+a)^2} = A sum e(ma) e^{-pi m^2/x} (poissonT); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.poissonT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poissonT

/-- info: 'TDLean.Constructive.Cx.poissonT_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poissonT_sum

