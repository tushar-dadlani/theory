/-
  TDLean.Audit.MillenniumWave10 -- axiom guards for BSD-2: `y² = x³ − x` has rank 0, by Fermat's
  descent (`TDLean/Millennium/BSDRank.lean`, choice-free) and its classical bridge to mathlib's
  points (`TDLean/Millennium/BSDRankBridge.lean`).
-/
import TDLean.Millennium.BSDRankBridge

-- Choice-free.

/-- info: 'TDLean.Millennium.BSD.CF.sq_of_coprime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sq_of_coprime

/-- info: 'TDLean.Millennium.BSD.CF.pyth_param' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.pyth_param

/-- info: 'TDLean.Millennium.BSD.CF.legs_not_both_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.legs_not_both_odd

/-- info: 'TDLean.Millennium.BSD.CF.cop_leg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cop_leg

/-- info: 'TDLean.Millennium.BSD.CF.fermat_quartic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.fermat_quartic

/-- info: 'TDLean.Millennium.BSD.CF.sqrt2_irr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.sqrt2_irr

/-- info: 'TDLean.Millennium.BSD.CF.no_square_triangle' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.no_square_triangle

/-- info: 'TDLean.Millennium.BSD.CF.curve_Y_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.curve_Y_zero

/-- info: 'TDLean.Millennium.BSD.CF.curve_points' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.curve_points

-- The bridge (classical).

/-- info: 'TDLean.Millennium.BSD.E32_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E32_affine

/-- info: 'TDLean.Millennium.BSD.E32_two_torsion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E32_two_torsion

/-- info: 'TDLean.Millennium.BSD.E32_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.E32_rank
