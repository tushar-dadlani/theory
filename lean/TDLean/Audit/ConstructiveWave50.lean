/-
  TDLean.Audit.ConstructiveWave50 -- axiom guards for: Constructive ladder -- the terms `n^{-s}`
  of a Dirichlet series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.DirichletTerm

/-! ### Constructive ladder -- `exp` inequalities, `log (n+1)`, the telescoping bound, `n^{-s}`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.exp_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_mono

/-- info: 'TDLean.Constructive.R.le_of_exp_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.le_of_exp_le

/-- info: 'TDLean.Constructive.R.one_add_le_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.one_add_le_exp

/-- info: 'TDLean.Constructive.R.one_sub_le_exp_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.one_sub_le_exp_neg

/-- info: 'TDLean.Constructive.R.lnat_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_le

/-- info: 'TDLean.Constructive.R.lnat_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_nonneg

/-- info: 'TDLean.Constructive.R.lnat_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_zero

/-- info: 'TDLean.Constructive.R.exp_neg_lnat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_neg_lnat

/-- info: 'TDLean.Constructive.R.lnat_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_gap

/-- info: 'TDLean.Constructive.R.rpow_anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_anti

/-- info: 'TDLean.Constructive.R.rpow_telescope' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_telescope

/-- info: 'TDLean.Constructive.R.abs_cos_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_cos_le_one

/-- info: 'TDLean.Constructive.R.abs_sin_le_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.abs_sin_le_one

/-- info: 'TDLean.Constructive.Cx.npow_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_zero

/-- info: 'TDLean.Constructive.Cx.norm_npow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_npow_le
