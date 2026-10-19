/-
  TDLean.Audit.ConstructiveWave163 -- axiom guards for: Constructive ladder --
  Stirling's formula Gamma = c exp(phi + rho)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxStirling

/-- info: 'TDLean.Constructive.Cx.exa_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exa_alg

/-- info: 'TDLean.Constructive.Cx.st_bd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.st_bd_alg

/-- info: 'TDLean.Constructive.Cx.Hn_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hn_exp

/-- info: 'TDLean.Constructive.Cx.tau_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tau_small

/-- info: 'TDLean.Constructive.Cx.me_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.me_alg

/-- info: 'TDLean.Constructive.Cx.H_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.H_close

/-- info: 'TDLean.Constructive.Cx.bdd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bdd_alg

/-- info: 'TDLean.Constructive.Cx.tri_alg'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tri_alg'

/-- info: 'TDLean.Constructive.Cx.g0h_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0h_alg

/-- info: 'TDLean.Constructive.Cx.conv_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_eqv

/-- info: 'TDLean.Constructive.Cx.stir_est' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stir_est

/-- info: 'TDLean.Constructive.Cx.regime_m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.regime_m

/-- info: 'TDLean.Constructive.Cx.R.add_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.add_nn

/-- info: 'TDLean.Constructive.Cx.half_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_bound

/-- info: 'TDLean.Constructive.Cx.stir_dd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stir_dd

/-- info: 'TDLean.Constructive.Cx.dd_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dd_final

/-- info: 'TDLean.Constructive.Cx.stir_k' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stir_k

/-- info: 'TDLean.Constructive.Cx.stirling_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stirling_core

/-- info: 'TDLean.Constructive.Cx.cb_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cb_nonneg

/-- info: 'TDLean.Constructive.Cx.stirling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stirling

/-- info: 'TDLean.Constructive.Cx.stirling_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.stirling_exp
