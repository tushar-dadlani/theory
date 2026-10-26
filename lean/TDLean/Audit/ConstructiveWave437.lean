/-
  TDLean.Audit.ConstructiveWave437 -- axiom guards for: W437 pointwise polynomial lower bound and rescaling.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPdil
import TDLean.Constructive.CxPolyPt

/-! ### W437 pointwise polynomial lower bound and rescaling

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.poly_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poly_pt

/-- info: 'TDLean.Constructive.Cx.peval_pdil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_pdil

/-- info: 'TDLean.Constructive.Cx.pcoef_pdil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcoef_pdil

/-- info: 'TDLean.Constructive.Cx.presc_lead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.presc_lead

/-- info: 'TDLean.Constructive.Cx.presc_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.presc_eval

/-- info: 'TDLean.Constructive.Cx.resc_model' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.resc_model

