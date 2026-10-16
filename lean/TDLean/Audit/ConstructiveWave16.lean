/-
  TDLean.Audit.ConstructiveWave16 -- axiom guards for: Constructive ladder -- `exp` uniformly
  continuous; its integral.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ExpUC

/-! ### Constructive ladder -- `exp` is Lipschitz at real points; `∫ exp` constructed

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.exp_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_lip

/-- info: 'TDLean.Constructive.R.exp_ucOn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_ucOn

/-- info: 'TDLean.Constructive.R.exp_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_bounded

/-- info: 'TDLean.Constructive.R.integral_exp_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_exp_eq

/-- info: 'TDLean.Constructive.R.ftc_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ftc_exp
