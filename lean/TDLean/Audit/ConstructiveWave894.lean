/-
  TDLean.Audit.ConstructiveWave894 -- axiom guards for: the digamma term split: wPsi = Σ_k ∫ tfW·wsT_k − γ·∫ tfW (wPsi_split); Move 10

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiLink

/-! ### W894

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.tdecay_cmul'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tdecay_cmul'

/-- info: 'TDLean.Constructive.Cx.psiD_loc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiD_loc

/-- info: 'TDLean.Constructive.Cx.psiD_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiD_dec

/-- info: 'TDLean.Constructive.Cx.psi_pt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi_pt

/-- info: 'TDLean.Constructive.Cx.wPsi_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.wPsi_split
