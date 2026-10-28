/-
  TDLean.Audit.ConstructiveWave567 -- axiom guards for: W567: the sharp Euler–Maclaurin remainder.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMTay

/-! ### W567: the sharp Euler–Maclaurin remainder

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.emS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emS

/-- info: 'TDLean.Constructive.Cx.emTK_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emTK_eqv

/-- info: 'TDLean.Constructive.Cx.emF_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emF_tay

/-- info: 'TDLean.Constructive.Cx.tayF_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tayF_split

/-- info: 'TDLean.Constructive.Cx.emterm_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emterm_tay

/-- info: 'TDLean.Constructive.Cx.tail_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tail_of_sq

/-- info: 'TDLean.Constructive.Cx.emtail_tay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emtail_tay

