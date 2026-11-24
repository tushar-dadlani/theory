/-
  TDLean.Audit.ConstructiveWave1330 -- axiom guards for: W1330: Dirichlet series with coefficient data continued by Abel summation (lchL, lch_abel, lchL_eq); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLchDef

/-! ### W1330: Dirichlet series with coefficient data continued by Abel summation (lchL, lch_abel, lchL_eq); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lchA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchA

/-- info: 'TDLean.Constructive.Cx.lchV_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchV_bound

/-- info: 'TDLean.Constructive.Cx.lchV_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchV_dbound

/-- info: 'TDLean.Constructive.Cx.lchL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchL

/-- info: 'TDLean.Constructive.Cx.lchL_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchL_eqv

/-- info: 'TDLean.Constructive.Cx.lchL_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchL_bd

/-- info: 'TDLean.Constructive.Cx.lch_abel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lch_abel

/-- info: 'TDLean.Constructive.Cx.lchT_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchT_dbound

/-- info: 'TDLean.Constructive.Cx.lchD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchD

/-- info: 'TDLean.Constructive.Cx.lchL_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchL_eq

