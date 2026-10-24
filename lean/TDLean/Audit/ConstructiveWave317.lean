/-
  TDLean.Audit.ConstructiveWave317 -- axiom guards for: Constructive ladder -- W317: explicit formula EF7d-b, the integrand is symmetric under conjugation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEFConj

/-! ### Constructive ladder -- W317: explicit formula EF7d-b, the integrand is symmetric under conjugation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.eta_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_conj

/-- info: 'TDLean.Constructive.Cx.cj_cD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_cD

/-- info: 'TDLean.Constructive.Cx.etaD_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.etaD_conj

/-- info: 'TDLean.Constructive.Cx.kern_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kern_conj

/-- info: 'TDLean.Constructive.Cx.cj_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cj_exp

/-- info: 'TDLean.Constructive.Cx.ePow_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ePow_conj

/-- info: 'TDLean.Constructive.Cx.GT_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GT_conj

/-- info: 'TDLean.Constructive.Cx.rint_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rint_conj
