/-
  TDLean.Audit.SymbolsCover12 -- axiom guards for TDLean.Symbols.CoqCover12 (unnamed Coq results,
  symbol ladder; tier L1).
-/
import TDLean.Symbols.CoqCover12

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.CoqCover12.tc_tables' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.tc_tables

/-- info: 'TDLean.Symbols.CoqCover12.tc_arith' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.tc_arith

/-- info: 'TDLean.Symbols.CoqCover12.tc_conj_phase_involutive' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.tc_conj_phase_involutive

/-- info: 'TDLean.Symbols.CoqCover12.tc_conj_dual_involutive_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.tc_conj_dual_involutive_of

/-- info: 'TDLean.Symbols.CoqCover12.tc_conj_dual_involutive_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.tc_conj_dual_involutive_false

/-- info: 'TDLean.Symbols.CoqCover12.tc_planes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.tc_planes

/-- info: 'TDLean.Symbols.CoqCover12.classical_plane_imaginary_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.classical_plane_imaginary_false

/-- info: 'TDLean.Symbols.CoqCover12.classical_plane_imaginary_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.classical_plane_imaginary_real

/-- info: 'TDLean.Symbols.CoqCover12.tc_euler_modulus' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.CoqCover12.tc_euler_modulus
