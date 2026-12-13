/-
  TDLean.Audit.SymbolsCover35 -- axiom guards for `TDLean.Symbols.CoqCover35`
  (unnamed results of `03-symbol-triangle/triadic_set_theory.v`). Tier L1.
-/
import TDLean.Symbols.CoqCover35

/-! ### `03-symbol-triangle/triadic_set_theory.v` -- unnamed-result covers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.CoqCover35.ordinal_facts' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover35.ordinal_facts
