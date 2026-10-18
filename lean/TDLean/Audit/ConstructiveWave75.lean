/-
  TDLean.Audit.ConstructiveWave75 -- axiom guards for: Constructive ladder --
  a calculus of uniform continuity, constant integrals, `∮ 1 dw = 0`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxUC

/-! ### Constructive ladder -- uniform continuity of sums, products, compositions, inverses;
`∫₀¹ c = c`; `∮ 1 = 0`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uc_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_const

/-- info: 'TDLean.Constructive.Cx.uc_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_add

/-- info: 'TDLean.Constructive.Cx.uc_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_neg

/-- info: 'TDLean.Constructive.Cx.uc_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_mul

/-- info: 'TDLean.Constructive.Cx.uc_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_comp

/-- info: 'TDLean.Constructive.Cx.inv_diff_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_diff_le

/-- info: 'TDLean.Constructive.Cx.uc_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uc_inv

/-- info: 'TDLean.Constructive.Cx.int01_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int01_const

/-- info: 'TDLean.Constructive.Cx.id_hasDerivOnD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.id_hasDerivOnD

/-- info: 'TDLean.Constructive.Cx.circ_one_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.circ_one_zero
