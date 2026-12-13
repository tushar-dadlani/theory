/-
  TDLean.Audit.SymbolsCover22 -- axiom guards for `TDLean.Symbols.CoqCover22`
  (unnamed Coq results of `03-symbol-triangle/`, agSL fork B). Tier L1 or fewer.
-/
import TDLean.Symbols.CoqCover22

/-- info: 'TDLean.Symbols.CoqCover22.phase_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover22.phase_table

/-- info: 'TDLean.Symbols.CoqCover22.tphase_tmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover22.tphase_tmul

/-- info: 'TDLean.Symbols.CoqCover22.tnum_phases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover22.tnum_phases

/-- info: 'TDLean.Symbols.CoqCover22.two_ab_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover22.two_ab_facts

