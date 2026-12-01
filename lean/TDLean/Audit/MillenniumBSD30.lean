/-
  TDLean.Audit.MillenniumBSD30 -- axiom guards for **`S_p ≡ 4i (mod 8)` for every prime `p ≡ 3 (mod 8)`, hence
  `L(E_p, 1) ≠ 0`** (`Millennium/BSDpKappaMod4`, `BSDpMod8`): `κ(P/Q) mod 4` depends only on `(P mod 8, Q mod 8)`
  (a self-certifying 48-class table, `kap_mod4`), `κ(4a/p) ≡ 3 + 2i (mod 4)` for `p ≡ 3 mod 8`, the reflection
  `κ(4(p−a)/p) = conj κ(4a/p)`, and the mod-8 count.
-/
import TDLean.Millennium.BSDpMod8

/-- info: 'TDLean.Millennium.BSD.KM8.kap_scale2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.kap_scale2

/-- info: 'TDLean.Millennium.BSD.KM8.kap_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.kap_shift

/-- info: 'TDLean.Millennium.BSD.KM8.kap_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.kap_neg

/-- info: 'TDLean.Millennium.BSD.KM8.kap_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.kap_mod4

/-- info: 'TDLean.Millennium.BSD.KM8.kappa_mod4_p3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.kappa_mod4_p3

/-- info: 'TDLean.Millennium.BSD.KM8.kappa_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.kappa_conj

/-- info: 'TDLean.Millennium.BSD.KM8.S_p_mod8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.S_p_mod8

/-- info: 'TDLean.Millennium.BSD.KM8.S_p_ne' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.S_p_ne

/-- info: 'TDLean.Millennium.BSD.KM8.rootNP_p3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.rootNP_p3

/-- info: 'TDLean.Millennium.BSD.KM8.LamP_one_ne_p3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.KM8.LamP_one_ne_p3
