/-
  TDLean.Audit.ConstructiveWave44 -- axiom guards for: Constructive ladder -- termwise
  differentiation of power series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSeriesDeriv

/-! ### Constructive ladder -- `(Σ aₙ zⁿ)' = Σ (n+1) aₙ₊₁ zⁿ` for `‖aₙ‖ ≤ B/n!`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.powRem_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.powRem_succ

/-- info: 'TDLean.Constructive.Cx.powRem_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.powRem_bound

/-- info: 'TDLean.Constructive.Cx.psumRem_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumRem_succ

/-- info: 'TDLean.Constructive.Cx.psumRem_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psumRem_bound

/-- info: 'TDLean.Constructive.Cx.dCoeffs_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dCoeffs_exp

/-- info: 'TDLean.Constructive.Cx.psum_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_rem

/-- info: 'TDLean.Constructive.Cx.psum_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psum_hasDeriv
