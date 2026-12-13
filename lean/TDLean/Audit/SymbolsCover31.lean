/-
  TDLean.Audit.SymbolsCover31 -- axiom guards for `TDLean.Symbols.CoqCover31`
  (unnamed results of `03-symbol-triangle/TriadicMeasure.v`). Tier L1.
-/
import TDLean.Symbols.CoqCover31

/-! ### `03-symbol-triangle/TriadicMeasure.v` -- unnamed-result covers

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.CoqCover31.event_laws' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover31.event_laws

/-- info: 'TDLean.Symbols.CoqCover31.measure_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover31.measure_table

/-- info: 'TDLean.Symbols.CoqCover31.measure_phase_compl' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover31.measure_phase_compl

/-- info: 'TDLean.Symbols.CoqCover31.measure_phase_probe_only' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover31.measure_phase_probe_only
