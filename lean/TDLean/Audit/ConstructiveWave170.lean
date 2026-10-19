/-
  TDLean.Audit.ConstructiveWave170 -- axiom guards for: Constructive ladder --
  polynomial coefficient, value and Lipschitz bounds

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPolyBd

/-- info: 'TDLean.Constructive.Cx.pS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pS

/-- info: 'TDLean.Constructive.Cx.pS_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pS_nonneg

/-- info: 'TDLean.Constructive.Cx.pcoef_le_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pcoef_le_S

/-- info: 'TDLean.Constructive.Cx.pS_padd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pS_padd

/-- info: 'TDLean.Constructive.Cx.pS_pscale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pS_pscale

/-- info: 'TDLean.Constructive.Cx.pS_pmulLin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pS_pmulLin

/-- info: 'TDLean.Constructive.Cx.pS_pshift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pS_pshift

/-- info: 'TDLean.Constructive.Cx.plip_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.plip_alg

/-- info: 'TDLean.Constructive.Cx.peval_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_bound

/-- info: 'TDLean.Constructive.Cx.Lp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lp

/-- info: 'TDLean.Constructive.Cx.Lp_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lp_nonneg

/-- info: 'TDLean.Constructive.Cx.peval_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.peval_lip
