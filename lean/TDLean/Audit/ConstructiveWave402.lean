/-
  TDLean.Audit.ConstructiveWave402 -- axiom guards for: Constructive ladder -- W402: psi from a uniformly zero-free half-plane, explicit.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZFHPsi

/-! ### Constructive ladder -- W402: psi from a uniformly zero-free half-plane, explicit

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ZFC.Fx_ucs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.Fx_ucs

/-- info: 'TDLean.Constructive.Cx.ZFC.psi_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ZFC.psi_bd

/-- info: 'TDLean.Constructive.Cx.mkZFC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mkZFC

/-- info: 'TDLean.Constructive.Cx.ldHyp_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldHyp_of

