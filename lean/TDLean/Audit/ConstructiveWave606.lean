/-
  TDLean.Audit.ConstructiveWave606 -- axiom guards for: Derivatives at the rational points of an interval (W606).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDerivIQ

/-! ### Derivatives at the rational points of an interval (W606)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.ftcI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.ftcI

/-- info: 'TDLean.Constructive.R.integral_eq_of_derivI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.integral_eq_of_derivI

/-- info: 'TDLean.Constructive.R.HasDerivIQ.lin_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivIQ.lin_mul

/-- info: 'TDLean.Constructive.R.comp_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.comp_core

/-- info: 'TDLean.Constructive.R.HasDerivIQ.comp_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.HasDerivIQ.comp_pos

/-- info: 'TDLean.Constructive.Cx.normSq_derivIQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_derivIQ

