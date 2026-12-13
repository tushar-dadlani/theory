/-
  TDLean.Audit.SymbolsCover37 -- axiom guards for `TDLean.Symbols.CoqCover37`
  (unnamed results of `03-symbol-triangle/triadic_real_numbers.v`). Tier L1.
-/
import TDLean.Symbols.CoqCover37

/-! ### `03-symbol-triangle/triadic_real_numbers.v` -- unnamed-result covers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.CoqCover37.treal_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover37.treal_facts

/-- info: 'TDLean.Symbols.CoqCover37.i_to_n_through_omega_false' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover37.i_to_n_through_omega_false
