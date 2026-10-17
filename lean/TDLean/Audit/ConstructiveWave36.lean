/-
  TDLean.Audit.ConstructiveWave36 -- axiom guards for: Constructive ladder -- `log (exp w) = w`,
  and the logarithm on the upper and lower half-planes.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.LogExp

/-! ### Constructive ladder -- `log ∘ exp = id` on a strip; `logUp`, `logDown`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.exp_sq_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_sq_norm

/-- info: 'TDLean.Constructive.R.div_exp_eq_tan' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.div_exp_eq_tan

/-- info: 'TDLean.Constructive.Cx.log_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.log_exp

/-- info: 'TDLean.Constructive.Cx.logUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logUp

/-- info: 'TDLean.Constructive.Cx.exp_logUp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_logUp

/-- info: 'TDLean.Constructive.Cx.exp_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_conj

/-- info: 'TDLean.Constructive.Cx.logDown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logDown

/-- info: 'TDLean.Constructive.Cx.exp_logDown' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_logDown
