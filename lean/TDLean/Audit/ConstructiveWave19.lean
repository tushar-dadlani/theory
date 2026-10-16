/-
  TDLean.Audit.ConstructiveWave19 -- axiom guards for: Constructive ladder -- practical evaluation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.Fast

/-! ### Constructive ladder -- normalised rationals; fast `exp` and `log`, the same reals;
the sharper bound `⌈|x₀|⌉ + 2`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Q.norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.norm

/-- info: 'TDLean.Constructive.Q.norm_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Q.norm_eqv

/-- info: 'TDLean.Constructive.tmN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tmN

/-- info: 'TDLean.Constructive.tayN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tayN

/-- info: 'TDLean.Constructive.tayN_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.tayN_eqv

/-- info: 'TDLean.Constructive.R.expN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.expN

/-- info: 'TDLean.Constructive.R.expN_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.expN_eqv

/-- info: 'TDLean.Constructive.lgPN_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.lgPN_eq

/-- info: 'TDLean.Constructive.R.logSeqN_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.logSeqN_eq

/-- info: 'TDLean.Constructive.R.logN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.logN

/-- info: 'TDLean.Constructive.R.logN_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.logN_eqv

/-- info: 'TDLean.Constructive.R.abs_le_ceilN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_le_ceilN

/-- info: 'TDLean.Constructive.R.bound_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.bound_spec

/-- info: 'TDLean.Constructive.R.two_le_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.two_le_bound
