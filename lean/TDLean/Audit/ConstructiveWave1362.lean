/-
  TDLean.Audit.ConstructiveWave1362 -- axiom guards for: W1362: functional equation and Gauss sign for odd characters mod 3, 4.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddM4

/-! ### W1362: functional equation and Gauss sign for odd characters mod 3, 4

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.PsiO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsiO

/-- info: 'TDLean.Constructive.Cx.PsiO_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PsiO_respects

/-- info: 'TDLean.Constructive.Cx.LamO' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamO

/-- info: 'TDLean.Constructive.Cx.LamO_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamO_eq

/-- info: 'TDLean.Constructive.Cx.hf3_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hf3_inv

/-- info: 'TDLean.Constructive.Cx.LamO_symm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamO_symm

/-- info: 'TDLean.Constructive.Cx.epsO_fix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsO_fix

/-- info: 'TDLean.Constructive.Cx.epsO_eq_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsO_eq_one

/-- info: 'TDLean.Constructive.Cx.LamO_fe_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamO_fe_one

/-- info: 'TDLean.Constructive.Cx.expneg_le_ofW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.expneg_le_ofW

/-- info: 'TDLean.Constructive.Cx.qtoN_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qtoN_bd

/-- info: 'TDLean.Constructive.Cx.exp_ge_of_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_ge_of_cube

/-- info: 'TDLean.Constructive.Cx.qN_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qN_cube

/-- info: 'TDLean.Constructive.Cx.psiO_head' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiO_head

/-- info: 'TDLean.Constructive.Cx.psiO_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiO_tail

/-- info: 'TDLean.Constructive.Cx.psiO_tail0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psiO_tail0

/-- info: 'TDLean.Constructive.Cx.cert3o_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cert3o_0

/-- info: 'TDLean.Constructive.Cx.cert4o_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cert4o_1

/-- info: 'TDLean.Constructive.Cx.cube3_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cube3_tail

/-- info: 'TDLean.Constructive.Cx.cube4_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cube4_tail

/-- info: 'TDLean.Constructive.Cx.psi3o_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi3o_apart

/-- info: 'TDLean.Constructive.Cx.psi4o_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.psi4o_apart

/-- info: 'TDLean.Constructive.Cx.epsO_one_chi3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsO_one_chi3

/-- info: 'TDLean.Constructive.Cx.epsO_one_chi4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.epsO_one_chi4

/-- info: 'TDLean.Constructive.Cx.LamO_fe_chi3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamO_fe_chi3

/-- info: 'TDLean.Constructive.Cx.LamO_fe_chi4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LamO_fe_chi4

