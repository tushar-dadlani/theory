/-
  TDLean.Audit.ConstructiveWave103 -- axiom guards for: Constructive ladder --
  Newman's function on Newman's rectangle.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanGlobal

/-! ### Constructive ladder -- one derivative modulus, Cauchy's theorem and formula for g

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.wide_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wide_cover

/-- info: 'TDLean.Constructive.Cx.gTot_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTot_eq

/-- info: 'TDLean.Constructive.Cx.gTot_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTot_phi

/-- info: 'TDLean.Constructive.Cx.gTot_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTot_deriv

/-- info: 'TDLean.Constructive.Cx.gTot_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTot_ucs

/-- info: 'TDLean.Constructive.Cx.gTot_rect_cauchy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTot_rect_cauchy

/-- info: 'TDLean.Constructive.Cx.gTot_cif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTot_cif
