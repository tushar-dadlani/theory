/-
  TDLean.Audit.ConstructiveWave89 -- axiom guards for: Constructive ladder --
  the `ψ`-form near `s = 1`: `−(η + (s−1)η')/(1 + (s−1)η)` is differentiable.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPsiHolo

/-! ### Constructive ladder -- constants, `s − 1`, bounds;
the pole-free `−ζ'/ζ − 1/(s−1)` differentiable

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.const_hasDerivOnD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.const_hasDerivOnD

/-- info: 'TDLean.Constructive.Cx.sub1_hasDerivOnD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.sub1_hasDerivOnD

/-- info: 'TDLean.Constructive.Cx.bd_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bd_add

/-- info: 'TDLean.Constructive.Cx.bd_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bd_mul

/-- info: 'TDLean.Constructive.Cx.D8_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.D8_one

/-- info: 'TDLean.Constructive.Cx.pNum_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pNum_holo

/-- info: 'TDLean.Constructive.Cx.pDen_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pDen_holo

/-- info: 'TDLean.Constructive.Cx.pDenD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pDenD_bd

/-- info: 'TDLean.Constructive.Cx.pInv_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pInv_holo

/-- info: 'TDLean.Constructive.Cx.pNum_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pNum_bd

/-- info: 'TDLean.Constructive.Cx.pNumD_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pNumD_bd

/-- info: 'TDLean.Constructive.Cx.psiPole_holo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiPole_holo
