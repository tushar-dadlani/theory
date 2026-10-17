/-
  TDLean.Audit.ConstructiveWave37 -- axiom guards for: Constructive ladder -- the logarithms
  agree on overlaps.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.LogAgree

/-! ### Constructive ladder -- `arctan t + arctan (1/t) = π/2`; `log = logUp = logDown` on overlaps

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.arctan_nonneg_on' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_nonneg_on

/-- info: 'TDLean.Constructive.R.arctan_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_nonneg

/-- info: 'TDLean.Constructive.R.arctan_add_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_add_alg

/-- info: 'TDLean.Constructive.R.arctan_add_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_add_inv

/-- info: 'TDLean.Constructive.Cx.log_eqv_logUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_eqv_logUp

/-- info: 'TDLean.Constructive.Cx.log_eqv_logDown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_eqv_logDown
