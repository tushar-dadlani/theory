/-
  TDLean.Audit.ConstructiveWave48 -- axiom guards for: Constructive ladder -- termwise
  differentiation inside the radius.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRadiusDeriv

/-! ### Constructive ladder -- `(Σ aₙ zⁿ)' = Σ (n+1) aₙ₊₁ zⁿ` on `‖z‖ ≤ ρ m/(m+1)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.qsum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.qsum_shift

/-- info: 'TDLean.Constructive.geo_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.geo_sum_le

/-- info: 'TDLean.Constructive.lin_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lin_sum_le

/-- info: 'TDLean.Constructive.qT_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.qT_sum_le

/-- info: 'TDLean.Constructive.qT_scale' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.qT_scale

/-- info: 'TDLean.Constructive.Cx.powRem_bound_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.powRem_bound_q

/-- info: 'TDLean.Constructive.Cx.rho_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rho_shift

/-- info: 'TDLean.Constructive.Cx.dCoeffs_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dCoeffs_rho

/-- info: 'TDLean.Constructive.Cx.rem_term_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rem_term_rho

/-- info: 'TDLean.Constructive.Cx.psumRem_bound_rho' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumRem_bound_rho

/-- info: 'TDLean.Constructive.Cx.psumRho_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumRho_rem

/-- info: 'TDLean.Constructive.Cx.psumRho_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumRho_hasDeriv
