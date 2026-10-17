/-
  TDLean.Audit.ConstructiveWave47 -- axiom guards for: Constructive ladder -- power series with
  radius `ρ`, by rescaling.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRescale

/-! ### Constructive ladder -- `Σ aₙ zⁿ` for `‖aₙ‖ ρⁿ ≤ B` on `‖z‖ ≤ ρ m/(m+1)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.qpw_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.qpw_mul

/-- info: 'TDLean.Constructive.Cx.term_bound_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.term_bound_rho

/-- info: 'TDLean.Constructive.Cx.psumRho_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumRho_spec

/-- info: 'TDLean.Constructive.Cx.psumRho_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumRho_respects

/-- info: 'TDLean.Constructive.Cx.rhoCoeffs_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhoCoeffs_one

/-- info: 'TDLean.Constructive.Cx.pow_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_mul

/-- info: 'TDLean.Constructive.Cx.psumT_terms' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumT_terms

/-- info: 'TDLean.Constructive.Cx.geom_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geom_rho

/-- info: 'TDLean.Constructive.Cx.psumT_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumT_eqv

/-- info: 'TDLean.Constructive.Cx.pow_bound_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_bound_q
