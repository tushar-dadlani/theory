/-
  TDLean.Audit.CxEllLiouvilleGuards -- axiom guards for route C, C3-4 (U₀): the elliptic
  Liouville lemma (an entire `ℤ + ℤi`-periodic function is constant), via Fejér uniqueness
  (`CxEllFejU`), horizontal Fourier coefficients and Cauchy on rectangles (`CxEllCoef`), the
  Fourier–Liouville core on the imaginary axis (`CxEllCore`) and the full lemma
  (`CxEllLiouville`).

  A separate module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxEllLiouville

/-! ### C3-4 (U₀): elliptic Liouville

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.esum_zeroE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_zeroE

/-- info: 'TDLean.Constructive.Cx.int_HK_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_HK_zero

/-- info: 'TDLean.Constructive.Cx.fejer_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fejer_unique

/-- info: 'TDLean.Constructive.Cx.Ent.congrEl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Ent.congrEl

/-- info: 'TDLean.Constructive.Cx.elExpEnt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.elExpEnt

/-- info: 'TDLean.Constructive.Cx.el_coef_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_coef_shift

/-- info: 'TDLean.Constructive.Cx.el_coef_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_coef_rel

/-- info: 'TDLean.Constructive.Cx.el_vper1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_vper1

/-- info: 'TDLean.Constructive.Cx.el_vper2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_vper2

/-- info: 'TDLean.Constructive.Cx.el_fix_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_fix_zero

/-- info: 'TDLean.Constructive.Cx.el_cI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_cI

/-- info: 'TDLean.Constructive.Cx.el_coefF_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_coefF_zero

/-- info: 'TDLean.Constructive.Cx.el_four_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_four_zero

/-- info: 'TDLean.Constructive.Cx.el_four_H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_four_H

/-- info: 'TDLean.Constructive.Cx.el_axis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_axis

/-- info: 'TDLean.Constructive.Cx.el_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_core

/-- info: 'TDLean.Constructive.Cx.el_rat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.el_rat

/-- info: 'TDLean.Constructive.Cx.ell_liouville' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ell_liouville

/-- info: 'TDLean.Constructive.Cx.ell_liouville2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ell_liouville2

/-- info: 'TDLean.Constructive.Cx.ell_liouville_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ell_liouville_odd
