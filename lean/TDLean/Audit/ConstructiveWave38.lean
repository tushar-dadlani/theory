/-
  TDLean.Audit.ConstructiveWave38 -- axiom guards for: Constructive ladder -- `exp` is injective
  on strips.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ExpInj

/-! ### Constructive ladder -- `cos ≥ −9/20` on `[−2, 2]`; `cis d = 1` on `|d| ≤ 6`; `exp` injective

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.cosT_ge3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cosT_ge3

/-- info: 'TDLean.Constructive.cosT3_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.cosT3_ge

/-- info: 'TDLean.Constructive.R.cos_ofQ_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_ofQ_ge

/-- info: 'TDLean.Constructive.R.cos_ge_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cos_ge_real

/-- info: 'TDLean.Constructive.R.eqv_zero_of_mul_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_zero_of_mul_pos

/-- info: 'TDLean.Constructive.R.triple_cos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.triple_cos

/-- info: 'TDLean.Constructive.R.triple_sin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.triple_sin

/-- info: 'TDLean.Constructive.R.eqv_zero_of_cis_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_zero_of_cis_one

/-- info: 'TDLean.Constructive.R.eqv_of_mul_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.eqv_of_mul_eqv

/-- info: 'TDLean.Constructive.Cx.exp_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_inj
