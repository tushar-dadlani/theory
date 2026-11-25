/-
  TDLean.Audit.ConstructiveWave1354 -- axiom guards for: W1354: odd twisted Poisson summation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddP4

/-! ### W1354: odd twisted Poisson summation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.step_lt1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.step_lt1

/-- info: 'TDLean.Constructive.Cx.step_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.step_pos

/-- info: 'TDLean.Constructive.Cx.step_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.step_abs

/-- info: 'TDLean.Constructive.Cx.oddUniq_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.oddUniq_alg

/-- info: 'TDLean.Constructive.Cx.rem_cmul_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rem_cmul_alg

/-- info: 'TDLean.Constructive.Cx.rem_add_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rem_add_alg

/-- info: 'TDLean.Constructive.Cx.oddC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.oddC

/-- info: 'TDLean.Constructive.Cx.poissonOdd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.poissonOdd

