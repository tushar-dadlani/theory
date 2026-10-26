/-
  TDLean.Audit.ConstructiveWave449 -- axiom guards for: W449 (Hardy G1): Gaussian under real imaginary shift.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGaussReal

/-! ### W449 (Hardy G1): Gaussian under real imaginary shift

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.intI_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_close

/-- info: 'TDLean.Constructive.Cx.gauss_ratq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_ratq

/-- info: 'TDLean.Constructive.Cx.gauss_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_real

/-- info: 'TDLean.Constructive.Cx.gauss_ft_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gauss_ft_real

