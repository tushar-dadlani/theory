/-
  TDLean.Audit.ConstructiveWave1334 -- axiom guards for: W1334: Dirichlet characters as data (LchChar, chZ_char, instances mod 3, 4, 5, 7, 8); L(s, chi) on Re s > 0 meets its Euler product (lchChar_euler, lchChar_lower); Move 21 L-function layer.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLchChar

/-! ### W1334: Dirichlet characters as data (LchChar, chZ_char, instances mod 3, 4, 5, 7, 8); L(s, chi) on Re s > 0 meets its Euler product (lchChar_euler, lchChar_lower); Move 21 L-function layer

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.LchChar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.LchChar

/-- info: 'TDLean.Constructive.Cx.lchChar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchChar

/-- info: 'TDLean.Constructive.Cx.lchChar_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchChar_eqv

/-- info: 'TDLean.Constructive.Cx.lchChar_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchChar_eq

/-- info: 'TDLean.Constructive.Cx.lchChar_euler' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchChar_euler

/-- info: 'TDLean.Constructive.Cx.lchChar_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lchChar_lower

/-- info: 'TDLean.Constructive.Cx.ofZ_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ofZ_mul

/-- info: 'TDLean.Constructive.Cx.esum_ofZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_ofZ

/-- info: 'TDLean.Constructive.Cx.chZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chZ

/-- info: 'TDLean.Constructive.Cx.chZ_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chZ_char

/-- info: 'TDLean.Constructive.Cx.chi3_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi3_char

/-- info: 'TDLean.Constructive.Cx.chi4_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi4_char

/-- info: 'TDLean.Constructive.Cx.chi5_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi5_char

/-- info: 'TDLean.Constructive.Cx.chi7_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi7_char

/-- info: 'TDLean.Constructive.Cx.chi8a_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi8a_char

/-- info: 'TDLean.Constructive.Cx.chi8b_char' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.chi8b_char

