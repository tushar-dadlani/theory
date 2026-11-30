/-
  TDLean.Audit.MillenniumBSD6 -- axiom guards for the Mellin side of the continuation of
  `L(y² = x³ − x, s)` in the choice-free Constructive tower (`Millennium/BSDMellinCx1..3.lean`):
  termwise Mellin transform of `Φ(u) = Σ aₙ e^{−2πn e^u/√32}`, the fold under the theta
  transformation `Φ(−u) = e^{2u}Φ(u)` (a hypothesis), holomorphy of the half-line integrals,
  and `Λ_E(w) = I(w) + I(2 − w)`: entire, `Λ_E(2 − w) = Λ_E(w)`, and equal to
  `(√32/2π)^w Γ(w) L(E, w)` on `Re w ≥ 3 + 1/(j+1)` given the theta transformation.
-/
import TDLean.Millennium.BSDMellinCx3

/-! ### BSD-3: Mellin side, choice-free

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.BSD.MCx.lB_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.lB_nonneg

/-- info: 'TDLean.Millennium.BSD.MCx.expLB_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.expLB_sq

/-- info: 'TDLean.Millennium.BSD.MCx.thBc_tpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.thBc_tpb

/-- info: 'TDLean.Millennium.BSD.MCx.mellinB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.mellinB

/-- info: 'TDLean.Millennium.BSD.MCx.tsumF_splitB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.tsumF_splitB

/-- info: 'TDLean.Millennium.BSD.MCx.aN_W32_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.aN_W32_bd

/-- info: 'TDLean.Millennium.BSD.MCx.LB_W32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LB_W32

/-- info: 'TDLean.Millennium.BSD.MCx.mellin_W32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.mellin_W32

/-- info: 'TDLean.Millennium.BSD.MCx.hB_rpb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hB_rpb

/-- info: 'TDLean.Millennium.BSD.MCx.Hv_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.Hv_split

/-- info: 'TDLean.Millennium.BSD.MCx.foldB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.foldB

/-- info: 'TDLean.Millennium.BSD.MCx.IvC_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC_holo

/-- info: 'TDLean.Millennium.BSD.MCx.IvC_refl_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.IvC_refl_holo

/-- info: 'TDLean.Millennium.BSD.MCx.LamB_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamB_holo

/-- info: 'TDLean.Millennium.BSD.MCx.LamB_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamB_symm

/-- info: 'TDLean.Millennium.BSD.MCx.LamB_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamB_eq

/-- info: 'TDLean.Millennium.BSD.MCx.LamE_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE_holo

/-- info: 'TDLean.Millennium.BSD.MCx.LamE_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE_symm

/-- info: 'TDLean.Millennium.BSD.MCx.LamE_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamE_eq
