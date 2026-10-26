/-
  TDLean.Audit.ConstructiveWave445 -- axiom guards for: W445 theta series at complex arguments.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxThetaCx

/-! ### W445 theta series at complex arguments

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.exp_neg_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_sq

/-- info: 'TDLean.Constructive.Cx.exp_neg_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_neg_cube

/-- info: 'TDLean.Constructive.Cx.tmC_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tmC_dbound

/-- info: 'TDLean.Constructive.Cx.tdC_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tdC_dbound

/-- info: 'TDLean.Constructive.Cx.tm_rem1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tm_rem1

/-- info: 'TDLean.Constructive.Cx.tmC_rem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tmC_rem

/-- info: 'TDLean.Constructive.Cx.psiC_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiC_hasDeriv

