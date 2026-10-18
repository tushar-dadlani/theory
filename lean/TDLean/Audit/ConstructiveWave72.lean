/-
  TDLean.Audit.ConstructiveWave72 -- axiom guards for: Constructive ladder --
  `Φ(s) − 1/(s−1)` near `s = 1`, including `s = 1`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPhiPole

/-! ### Constructive ladder -- `Ψ = −(η + (s−1)η')/(1 + (s−1)η) − R`;
`Ψ + 1/(s−1) = Φ`; `Ψ(1) = −γ − R(1)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pd_alg

/-- info: 'TDLean.Constructive.Cx.zeta_inv_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_inv_alg

/-- info: 'TDLean.Constructive.Cx.PsiOne_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsiOne_eq

/-- info: 'TDLean.Constructive.Cx.apartOneAdd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apartOneAdd

/-- info: 'TDLean.Constructive.Cx.re_near_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_near_one

/-- info: 'TDLean.Constructive.Cx.edom_pole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.edom_pole

/-- info: 'TDLean.Constructive.Cx.rhalf_pole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhalf_pole

/-- info: 'TDLean.Constructive.Cx.pole_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pole_q

/-- info: 'TDLean.Constructive.Cx.pole_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pole_small

/-- info: 'TDLean.Constructive.Cx.PhiPole_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PhiPole_eq

/-- info: 'TDLean.Constructive.Cx.PhiPole_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PhiPole_one
