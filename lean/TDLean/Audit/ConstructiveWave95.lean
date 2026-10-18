/-
  TDLean.Audit.ConstructiveWave95 -- axiom guards for: Constructive ladder --
  Newman's function is holomorphic near the closed half-plane.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxNewmanG

/-! ### Constructive ladder -- both forms of g, agreement on Re s > 1, holomorphy near every point

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gTheta_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTheta_eq

/-- info: 'TDLean.Constructive.Cx.gPsi_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPsi_eq

/-- info: 'TDLean.Constructive.Cx.holo_nQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.holo_nQ

/-- info: 'TDLean.Constructive.Cx.gPsi_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPsi_holo

/-- info: 'TDLean.Constructive.Cx.gTheta_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTheta_holo

/-- info: 'TDLean.Constructive.R.abs_sub_seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_sub_seq

/-- info: 'TDLean.Constructive.Cx.newman_cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.newman_cover

/-- info: 'TDLean.Constructive.Cx.nmT_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nmT_spec

/-- info: 'TDLean.Constructive.Cx.gTheta_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gTheta_near

/-- info: 'TDLean.Constructive.Cx.gPsi_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gPsi_near
