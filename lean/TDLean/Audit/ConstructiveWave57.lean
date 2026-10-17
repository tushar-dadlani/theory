/-
  TDLean.Audit.ConstructiveWave57 -- axiom guards for: Constructive ladder -- symbolic derivatives
  of polynomial expressions, and the per-prime 3–4–1 inequality.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.ThreeFourOne

/-! ### Constructive ladder -- `RE.hasDeriv`; `(1−r)⁶ N₁⁴ N₂ ≤ 1` without logarithms

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.RE.hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.hasDeriv

/-- info: 'TDLean.Constructive.RE.pbd_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.pbd_spec

/-- info: 'TDLean.Constructive.RE.toR_envU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.toR_envU

/-- info: 'TDLean.Constructive.RE.dv_pw_toR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.dv_pw_toR

/-- info: 'TDLean.Constructive.RE.toR_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.RE.toR_respects

/-- info: 'TDLean.Constructive.R.cosk_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.cosk_rec

/-- info: 'TDLean.Constructive.R.geo_cos_sum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.geo_cos_sum

/-- info: 'TDLean.Constructive.R.geo_sum_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.geo_sum_real

/-- info: 'TDLean.Constructive.R.three_four_one_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.three_four_one_term

/-- info: 'TDLean.Constructive.R.pbr_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.pbr_nonneg

/-- info: 'TDLean.Constructive.fE_dv_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.fE_dv_eq

/-- info: 'TDLean.Constructive.fE_dv_nonpos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.fE_dv_nonpos

/-- info: 'TDLean.Constructive.R.three_four_one_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.three_four_one_prime
