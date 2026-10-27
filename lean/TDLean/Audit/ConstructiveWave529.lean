/-
  TDLean.Audit.ConstructiveWave529 -- axiom guards for: The negative side (Selberg D29).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxKneg

/-! ### The negative side (Selberg D29)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.θab_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.θab_anti

/-- info: 'TDLean.Constructive.Cx.cMol_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cMol_symm

/-- info: 'TDLean.Constructive.Cx.Hline_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Hline_neg

/-- info: 'TDLean.Constructive.Cx.Kmol_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kmol_swap

/-- info: 'TDLean.Constructive.Cx.Kmol_negM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Kmol_negM

/-- info: 'TDLean.Constructive.Cx.intI_negside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_negside

