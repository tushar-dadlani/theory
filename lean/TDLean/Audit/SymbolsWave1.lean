/-
  TDLean.Audit.SymbolsWave1 -- axiom guards for: Symbol ladder -- wave 1 (steps 1-3 and 2*3 -> primes).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Symbols.Fano
import TDLean.Symbols.Line
import TDLean.Symbols.Point
import TDLean.Symbols.Primes
import TDLean.Symbols.Triangle

/-! ### Symbol ladder -- wave 1 (steps 1-3 and 2*3 -> primes)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Symbols.Point.Sym1.isPoint_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Point.Sym1.isPoint_iff

/-- info: 'TDLean.Symbols.Point.Sym1.set1_master' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Point.Sym1.set1_master

/-- info: 'TDLean.Symbols.Line.Sym2.compose2_eq_and' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.Sym2.compose2_eq_and

/-- info: 'TDLean.Symbols.Line.Sym2.set2_duality' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.Sym2.set2_duality

/-- info: 'TDLean.Symbols.Line.Sym2.set2_is_line' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.Sym2.set2_is_line

/-- info: 'TDLean.Symbols.Line.IN.mulEquiv' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.IN.mulEquiv

/-- info: 'TDLean.Symbols.Line.half_step_uniquely_determined' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.half_step_uniquely_determined

/-- info: 'TDLean.Symbols.Line.half_step_in_R' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.half_step_in_R

/-- info: 'TDLean.Symbols.Line.halfstep_encoding_perfect' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.halfstep_encoding_perfect

/-- info: 'TDLean.Symbols.Line.encode_injective' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.encode_injective

/-- info: 'TDLean.Symbols.Line.encode_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.encode_surjective

/-- info: 'TDLean.Symbols.Line.halfstep_encoding_is_optimal' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.halfstep_encoding_is_optimal

/-- info: 'TDLean.Symbols.Line.encode_decode_with_fuel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Line.encode_decode_with_fuel

/-- info: 'TDLean.Symbols.Triangle.Sym3.compose3_assoc' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.Sym3.compose3_assoc

/-- info: 'TDLean.Symbols.Triangle.Sym3.compose3_eq' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.Sym3.compose3_eq

/-- info: 'TDLean.Symbols.Triangle.Sym3.compose3_eq_numberTheory' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.Sym3.compose3_eq_numberTheory

/-- info: 'TDLean.Symbols.Triangle.Sym3.set3_period_6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.Sym3.set3_period_6

/-- info: 'TDLean.Symbols.Triangle.Sym3.classify_mod_six' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.Sym3.classify_mod_six

/-- info: 'TDLean.Symbols.Triangle.CRT6.hex_classes_are_all_six' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.CRT6.hex_classes_are_all_six

/-- info: 'TDLean.Symbols.Triangle.CRT6.crtClass_mod' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.CRT6.crtClass_mod

/-- info: 'TDLean.Symbols.Triangle.CRT6.crtClass_bijective' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.CRT6.crtClass_bijective

/-- info: 'TDLean.Symbols.Triangle.Composition.gcd_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.Composition.gcd_eq

/-- info: 'TDLean.Symbols.Triangle.Composition.crt_correctness' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.Composition.crt_correctness

/-- info: 'TDLean.Symbols.Triangle.Composition.COMPOSITION_IS_CRT' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Triangle.Composition.COMPOSITION_IS_CRT

/-- info: 'TDLean.Symbols.Fano.sym7_equiv_nonzero' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Fano.sym7_equiv_nonzero

/-- info: 'TDLean.Symbols.Fano.collinear_iff_mem_lines' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Fano.collinear_iff_mem_lines

/-- info: 'TDLean.Symbols.Fano.fano_line_Map_I_out_N_in_false' depends on axioms: [propext,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Fano.fano_line_Map_I_out_N_in_false

/-- info: 'TDLean.Symbols.Fano.two_points_one_line' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Fano.two_points_one_line

/-- info: 'TDLean.Symbols.Fano.two_lines_one_point' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Fano.two_lines_one_point

/-- info: 'TDLean.Symbols.Fano.counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Fano.counts

/-- info: 'TDLean.Symbols.Primes.resonant_iff_position' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Primes.resonant_iff_position

/-- info: 'TDLean.Symbols.Primes.prime_mod_six' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Primes.prime_mod_six

/-- info: 'TDLean.Symbols.Primes.pow2_exp2_mod3_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Primes.pow2_exp2_mod3_false

/-- info: 'TDLean.Symbols.Primes.fermat_resonance_position_false' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Primes.fermat_resonance_position_false

/-- info: 'TDLean.Symbols.Primes.fermat_mod_six' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Primes.fermat_mod_six

/-- info: 'TDLean.Symbols.Primes.W_div_7_false' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Primes.W_div_7_false

/-- info: 'TDLean.Symbols.Primes.W_div_seven_iff' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Symbols.Primes.W_div_seven_iff

