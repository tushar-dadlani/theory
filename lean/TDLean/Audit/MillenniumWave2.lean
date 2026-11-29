/-
  TDLean.Audit.MillenniumWave2 -- axiom guards for BSD-1: Hasse's bound for the coefficients
  `a_p` of `Millennium.BSD.L` (`TDLean/Millennium/BSDHasse.lean`), by a bridge to the axiom-free
  `PureReal.Hasse.hasse`.
-/
import TDLean.Millennium.BSDHasse

/-- info: 'TDLean.Millennium.BSD.ap_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ap_sq_le

/-- info: 'TDLean.Millennium.BSD.ptN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.ptN_eq

/-- info: 'TDLean.Millennium.BSD.pointCount_eq_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.pointCount_eq_short

/-- info: 'TDLean.Millennium.BSD.eqn_iff_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.eqn_iff_short

/-- info: 'TDLean.Millennium.BSD.toShort_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.toShort_injective

/-- info: 'TDLean.Millennium.BSD.short_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.short_good

/-- info: 'TDLean.Millennium.BSD.small_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.small_two

/-- info: 'TDLean.Millennium.BSD.small_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.small_three

/-- info: 'TDLean.Millennium.BSD.countY_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.countY_eq

/-- info: 'TDLean.Millennium.BSD.countXY_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.countXY_eq

/-- info: 'TDLean.Millennium.BSD.onCurve_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.onCurve_iff

/-- info: 'TDLean.Millennium.BSD.sum_zmod_eq_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.sum_zmod_eq_range

/-- info: 'TDLean.Millennium.BSD.dist_sq_cast' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.dist_sq_cast

/-- info: 'TDLean.Millennium.BSD.short_identity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.short_identity

/-- info: 'TDLean.Millennium.BSD.short_disc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.short_disc
