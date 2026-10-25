/-
  TDLean.Audit.ConstructiveWave421 -- axiom guards for: W421: the Cauchy estimate on a rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCauchyEst

/-! ### W421: the Cauchy estimate on a rectangle

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.in_pbox_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.in_pbox_gen

/-- info: 'TDLean.Constructive.Cx.kern_side' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_side

/-- info: 'TDLean.Constructive.Cx.cauchy_est_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cauchy_est_holo

