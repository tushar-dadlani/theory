/-
  TDLean.Audit.ConstructiveWave136 -- axiom guards for: Constructive ladder --
  Fourier coefficients of the periodized Gaussian.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPoisson2

/-! ### Constructive ladder -- `ĉ_{jl} = c_{|j−l|} A`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gG_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gG_even

/-- info: 'TDLean.Constructive.Cx.coef_LInt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coef_LInt

/-- info: 'TDLean.Constructive.Cx.coefG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coefG

/-- info: 'TDLean.Constructive.Cx.int_FKF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_FKF
