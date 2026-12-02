/-
  TDLean.Audit.MillenniumFricke1 -- axiom guards for **the Fricke symmetry of `κ`** and the vanishing of
  Birch's sum `S_n` for odd `n ≡ 5, 7 (mod 8)` (`Millennium/BSDFricke1`).
-/
import TDLean.Millennium.BSDFricke1

/-- info: 'TDLean.Millennium.BSD.Fricke.kq_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Fricke.kq_shift

/-- info: 'TDLean.Millennium.BSD.Fricke.kq_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Fricke.kq_scale

/-- info: 'TDLean.Millennium.BSD.Fricke.kq_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Fricke.kq_W

/-- info: 'TDLean.Millennium.BSD.Fricke.kappa_eq_kq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.Fricke.kappa_eq_kq
