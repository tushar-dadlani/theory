/-
  TDLean.Audit.BSDp1BCWave1 -- axiom guards for BSDp1BCCong, BSDp1BCRep, BSDp1BC, BSDp1BCCurve: the
  uniform Barrucand–Cohn criterion `Zhao p ↔ ∀ x y, p ≠ x² + 32y²` for every prime `p ≡ 1 (mod 8)`
  (`BC.zhao_iff`), from the congruence `(−4)^{(p−1)/8} ≡ (−1)^y (mod p)` for any `p = x² + 8y²`
  (`BC.bc_cong`) and Euler's descent `p = x² + 8y²` (`BC.rep_x2_8y2`); and the second descent
  under `p ≠ x² + 32y²` (`BC.curve_pointsP1_ne`) -- exactly `[propext, Quot.sound]` (or fewer).
-/
import TDLean.Millennium.BSDp1BCCurve

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.BC.c8r_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.c8r_mul

/-- info: 'TDLean.Millennium.BSD.BC.c8_mul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.c8_mul

/-- info: 'TDLean.Millennium.BSD.BC.leg_two_c8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.leg_two_c8

/-- info: 'TDLean.Millennium.BSD.BC.leg_of_primes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.leg_of_primes

/-- info: 'TDLean.Millennium.BSD.BC.leg_x' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.leg_x

/-- info: 'TDLean.Millennium.BSD.BC.leg_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.leg_y

/-- info: 'TDLean.Millennium.BSD.BC.four_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.four_pow

/-- info: 'TDLean.Millennium.BSD.BC.sign_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.sign_eq

/-- info: 'TDLean.Millennium.BSD.BC.bc_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.bc_cong

/-- info: 'TDLean.Millennium.BSD.BC.exists_sqrt_neg_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.exists_sqrt_neg_two

/-- info: 'TDLean.Millennium.BSD.BC.centred' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.centred

/-- info: 'TDLean.Millennium.BSD.BC.desc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.desc

/-- info: 'TDLean.Millennium.BSD.BC.rep_x2_8y2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.rep_x2_8y2

/-- info: 'TDLean.Millennium.BSD.BC.ne_of_zhao' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.ne_of_zhao

/-- info: 'TDLean.Millennium.BSD.BC.zhao_of_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.zhao_of_ne

/-- info: 'TDLean.Millennium.BSD.BC.zhao_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.zhao_iff

/-- info: 'TDLean.Millennium.BSD.BC.zhao_iff'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.zhao_iff'

/-- info: 'TDLean.Millennium.BSD.BC.bc_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.bc_pos

/-- info: 'TDLean.Millennium.BSD.BC.curve_pointsP1_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.BC.curve_pointsP1_ne
