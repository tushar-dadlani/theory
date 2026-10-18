/-
  TDLean.Audit.ConstructiveWave90 -- axiom guards for: Constructive ladder --
  the Cauchy integral formula implies holomorphy.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxCIFHolo

/-! ### Constructive ladder -- Taylor expansion and a derivative from the Cauchy formula alone

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.taylor_cif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.taylor_cif

/-- info: 'TDLean.Constructive.Cx.F_eq_S_cif' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F_eq_S_cif

/-- info: 'TDLean.Constructive.Cx.cif_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cif_holo
