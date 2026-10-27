/-
  TDLean.Audit.ConstructiveWave538 -- axiom guards for: W538: the Euler-Maclaurin tail with the factor 1/|s-1| (Selberg L3a).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEMSharp

/-! ### W538: the Euler-Maclaurin tail with the factor 1/|s-1| (Selberg L3a)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.inv_le_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_le_T

/-- info: 'TDLean.Constructive.Cx.emterm_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emterm_sharp

/-- info: 'TDLean.Constructive.Cx.qsq_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qsq_tail

/-- info: 'TDLean.Constructive.Cx.dLim_le_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dLim_le_part

/-- info: 'TDLean.Constructive.Cx.emtail_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.emtail_sharp

