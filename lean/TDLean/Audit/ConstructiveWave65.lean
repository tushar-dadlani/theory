/-
  TDLean.Audit.ConstructiveWave65 -- axiom guards for: Constructive ladder -- multiplying
  Dirichlet series with an explicit rate (`(Σ a)(Σ b) = Σ a ∗ b`).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxDirMul

/-! ### Constructive ladder -- the square splits along the hyperbola; `(Σ a)(Σ b) = Σ a ∗ b`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.rpow_mono_n' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_mono_n

/-- info: 'TDLean.Constructive.R.rpow_mul_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_mul_nat

/-- info: 'TDLean.Constructive.R.rpow_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_split

/-- info: 'TDLean.Constructive.R.rpow_sum_le'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.rpow_sum_le'

/-- info: 'TDLean.Constructive.R.fsum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_le

/-- info: 'TDLean.Constructive.R.fsum_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_prod

/-- info: 'TDLean.Constructive.Cx.esum_plus' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_plus

/-- info: 'TDLean.Constructive.Cx.esum_tail'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_tail'

/-- info: 'TDLean.Constructive.Cx.esum_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_single

/-- info: 'TDLean.Constructive.Cx.esum_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_swap

/-- info: 'TDLean.Constructive.Cx.esum_prod' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_prod

/-- info: 'TDLean.Constructive.Cx.esum_norm_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_norm_le

/-- info: 'TDLean.Constructive.Cx.cond_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cond_split

/-- info: 'TDLean.Constructive.Cx.rect_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rect_split

/-- info: 'TDLean.Constructive.Cx.dconv_extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dconv_extend

/-- info: 'TDLean.Constructive.Cx.hyp_single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hyp_single

/-- info: 'TDLean.Constructive.Cx.tri_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.tri_collapse

/-- info: 'TDLean.Constructive.Cx.out_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.out_term

/-- info: 'TDLean.Constructive.Cx.out_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.out_bound

/-- info: 'TDLean.Constructive.Cx.dmul_finite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dmul_finite

/-- info: 'TDLean.Constructive.Cx.dmul_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dmul_bound

/-- info: 'TDLean.Constructive.Cx.dmul_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dmul_lim
