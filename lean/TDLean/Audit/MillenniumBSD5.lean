/-
  TDLean.Audit.MillenniumBSD5 -- axiom guards for BSD-5 (theta transformation, choice-free): the theta
  functional equation of the weight-2 CM form of `y² = x³ − x` (Cremona 32a2, `f = η(4τ)²η(8τ)²`) in the
  Constructive tower (`Constructive/CxBSDTh1..8.lean`): Fubini for dominated double series and sums over `ℤ`
  (translation, parity, Fubini), the lattice identity `θ_B(4y)Ψ₁(y) = 2θ_A(8y)Ψ₁(2y)`, the two
  one-dimensional transformations (`θ_A(1/v) = √v θ_B(v)` from Jacobi's `θ`, `Ψ₁` from `χ₄` with
  `τ(χ₄) = 2i`), and **`F(1/(32y)) = 32y²F(y)`**, **`Φ(−u) = e^{2u}Φ(u)`** for `F(y) = θ_A(8y)·4θ_O(32y)`,
  `Φ(u) = F(e^u/√32)`. All depend on `[propext, Quot.sound]` only.
-/
import TDLean.Constructive.CxBSDTh8

/-! ### BSD-5: theta transformation of 32a2, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.fubiniD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fubiniD

/-- info: 'TDLean.Constructive.Cx.bzs_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_shift

/-- info: 'TDLean.Constructive.Cx.bzs_fubini' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_fubini

/-- info: 'TDLean.Constructive.Cx.bzs_parity' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_parity

/-- info: 'TDLean.Constructive.Cx.bzs_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bzs_odd

/-- info: 'TDLean.Constructive.Cx.shear_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.shear_le

/-- info: 'TDLean.Constructive.Cx.lattice_bi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lattice_bi

/-- info: 'TDLean.Constructive.Cx.lattice_mellin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lattice_mellin

/-- info: 'TDLean.Constructive.Cx.thA_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.thA_transform

/-- info: 'TDLean.Constructive.Cx.psi1_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi1_transform

/-- info: 'TDLean.Constructive.Cx.F32_transform' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.F32_transform

/-- info: 'TDLean.Constructive.Cx.Phi32_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Phi32_feq
