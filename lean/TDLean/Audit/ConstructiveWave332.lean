/-
  TDLean.Audit.ConstructiveWave332 -- axiom guards for: Constructive ladder -- W332: EF10a, Landau's lemma for root-free products, the derivative.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLandauBC

/-! ### Constructive ladder -- W332: EF10a, Landau's lemma for root-free products, the derivative

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dsR_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsR_le

/-- info: 'TDLean.Constructive.Cx.gLD_poly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gLD_poly

/-- info: 'TDLean.Constructive.Cx.gLD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gLD_bd

/-- info: 'TDLean.Constructive.Cx.borel_logd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.borel_logd
