/-
  TDLean.Audit.ConstructiveWave367 -- axiom guards for: Constructive ladder -- W367: products over roots moved horizontally.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRootProd

/-! ### Constructive ladder -- W367: products over roots moved horizontally

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.prod_lowerR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prod_lowerR

/-- info: 'TDLean.Constructive.Cx.one_sub_ge_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.one_sub_ge_exp

/-- info: 'TDLean.Constructive.Cx.normSq_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_shift
