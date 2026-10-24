/-
  TDLean.Audit.ConstructiveWave362 -- axiom guards for: Constructive ladder -- W362: M_1 through the zero-free region.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxMuContour

/-! ### Constructive ladder -- W362: M_1 through the zero-free region

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.mu1_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mu1_bound

/-- info: 'TDLean.Constructive.Cx.contour_valU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.contour_valU

/-- info: 'TDLean.Constructive.Cx.rU_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rU_mu

/-- info: 'TDLean.Constructive.Cx.uTot_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uTot_bd
