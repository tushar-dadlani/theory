/-
  TDLean.Audit.ConstructiveWave290 -- axiom guards for: Constructive ladder -- W290: |zeta| >= 1/(2j+6) right of 1 + 1/(j+1); the model of (s-1)zeta at height T with any precision; root exclusion.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZModel
import TDLean.Constructive.CxZetaLowMu

/-! ### Constructive ladder -- W290: |zeta| >= 1/(2j+6) right of 1 + 1/(j+1); the model of (s-1)zeta at height T with any precision; root exclusion

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zeta_lower_mu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_lower_mu

/-- info: 'TDLean.Constructive.Cx.bpA_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bpA_ge

/-- info: 'TDLean.Constructive.Cx.zmodel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodel

/-- info: 'TDLean.Constructive.Cx.excl_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.excl_core

/-- info: 'TDLean.Constructive.Cx.root_excl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.root_excl

