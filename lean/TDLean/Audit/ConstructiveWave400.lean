/-
  TDLean.Audit.ConstructiveWave400 -- axiom guards for: Constructive ladder -- W400: the Perron contour in a zero-free half-plane.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxGReg
import TDLean.Constructive.CxZFHCont

/-! ### Constructive ladder -- W400: the Perron contour in a zero-free half-plane

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gQ_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gQ_respects

/-- info: 'TDLean.Constructive.Cx.gQ_Lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gQ_Lam

/-- info: 'TDLean.Constructive.Cx.gfam_Q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gfam_Q

/-- info: 'TDLean.Constructive.Cx.zr_edom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zr_edom

/-- info: 'TDLean.Constructive.Cx.ZFC.gcover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.gcover

/-- info: 'TDLean.Constructive.Cx.ZFC.gq_deriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.gq_deriv

/-- info: 'TDLean.Constructive.Cx.ZFC.holo_Hx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.holo_Hx

/-- info: 'TDLean.Constructive.Cx.ZFC.Hx_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.Hx_one

/-- info: 'TDLean.Constructive.Cx.ZFC.contour_val1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.contour_val1

/-- info: 'TDLean.Constructive.Cx.ZFC.edge_Lam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.edge_Lam

