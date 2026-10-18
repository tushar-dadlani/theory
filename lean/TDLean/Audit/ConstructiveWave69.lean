/-
  TDLean.Audit.ConstructiveWave69 -- axiom guards for: Constructive ladder --
  `R(s) = Σ_p log p p^{−2s}/(1 − p^{−s})` on `Re s > 1/2`.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRHalf

/-! ### Constructive ladder -- `p^{−σ} ≤ 4/5` for `σ ≥ 1/2`;
`R` on `Re s > 1/2`; `Rh = Rs = P₂` on `Re s > 1`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.lnat_one_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.lnat_one_ge

/-- info: 'TDLean.Constructive.R.exp_neg_quarter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.exp_neg_quarter

/-- info: 'TDLean.Constructive.R.rpow_le_45' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_le_45

/-- info: 'TDLean.Constructive.Cx.inv_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.inv_unique

/-- info: 'TDLean.Constructive.Cx.npow_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.npow_sq

/-- info: 'TDLean.Constructive.Cx.apartHalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apartHalf

/-- info: 'TDLean.Constructive.Cx.uh_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uh_norm

/-- info: 'TDLean.Constructive.Cx.half_le_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_le_re

/-- info: 'TDLean.Constructive.Cx.zhalf_double' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zhalf_double

/-- info: 'TDLean.Constructive.Cx.rhalf_of_zhalf' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rhalf_of_zhalf

/-- info: 'TDLean.Constructive.Cx.rTh_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rTh_bound

/-- info: 'TDLean.Constructive.Cx.rTh_eq_rT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rTh_eq_rT

/-- info: 'TDLean.Constructive.Cx.Rh_eq_Rs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rh_eq_Rs

/-- info: 'TDLean.Constructive.Cx.Rh_eq_P2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Rh_eq_P2
