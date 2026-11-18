/-
  TDLean.Audit.ConstructiveWave950 -- axiom guards for: a concrete member of the class: the hat of half-width 1/5 (hat15, weil_nonneg_hat15); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilP15Ex

/-! ### W950

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.hat15K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hat15K

/-- info: 'TDLean.Constructive.Cx.hat15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hat15

/-- info: 'TDLean.Constructive.Cx.hat15_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hat15_pos

/-- info: 'TDLean.Constructive.Cx.weil_nonneg_hat15' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.weil_nonneg_hat15
