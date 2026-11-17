/-
  TDLean.Audit.ConstructiveWave892 -- axiom guards for: the Weierstrass series ψ(w) = −γ + Σ(1/(k+1) − 1/(w+k)) on the right edge (psi_weier); Move 10, stage B

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiSeries

/-! ### W892

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.phs_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phs_alg

/-- info: 'TDLean.Constructive.Cx.dsum_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dsum_ws

/-- info: 'TDLean.Constructive.Cx.phDD_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.phDD_diff

/-- info: 'TDLean.Constructive.Cx.farOK_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.farOK_q

/-- info: 'TDLean.Constructive.Cx.dLim_eqv_of'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_eqv_of'

/-- info: 'TDLean.Constructive.Cx.one_strip3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_strip3

/-- info: 'TDLean.Constructive.Cx.psi1_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_eqv

/-- info: 'TDLean.Constructive.Cx.psi_weier' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_weier
