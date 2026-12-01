/-
  TDLean.Audit.MillenniumBSD28 -- axiom guards for **the root number of `E_p : y² = x³ − p²x` mod 8**
  (`Millennium/BSDpRoot`): Gauss's lemma for `2` (`gauss2`, Wilson-free), the second supplement
  `(2/p) = +1 ⇔ p ≡ ±1 mod 8`, the first supplement, `ε_p = +1 ⇔ p ≡ 1, 3 mod 8`, and `Λ_p(1) = 0` for
  `p ≡ 5, 7 mod 8`, all symbolic in `p`.
-/
import TDLean.Millennium.BSDpRoot

/-- info: 'TDLean.Millennium.BSD.MCx.gauss2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.gauss2

/-- info: 'TDLean.Millennium.BSD.MCx.leg_two_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.leg_two_mod8

/-- info: 'TDLean.Millennium.BSD.MCx.chiP_two_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chiP_two_mod8

/-- info: 'TDLean.Millennium.BSD.MCx.chiP_neg_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.chiP_neg_one

/-- info: 'TDLean.Millennium.BSD.MCx.rootNP_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.rootNP_mod8

/-- info: 'TDLean.Millennium.BSD.MCx.LamP_one_zero_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamP_one_zero_odd

/-- info: 'TDLean.Millennium.BSD.MCx.L_Wp_root_cf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.L_Wp_root_cf
