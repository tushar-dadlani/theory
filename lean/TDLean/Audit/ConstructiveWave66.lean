/-
  TDLean.Audit.ConstructiveWave66 -- axiom guards for: Constructive ladder -- `L(s) = Σ Λ(n) n^{−s}`
  and `L · ζ = −ζ'` by Dirichlet convolution (path B complete).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLambdaSeries

/-! ### Constructive ladder -- `Λ ∗ 1 = log`; `L(s) ζ(s) = −ζ'(s)`

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.R.fsum_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.fsum_shift

/-- info: 'TDLean.Constructive.R.vonM_divisor_sum'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.vonM_divisor_sum'

/-- info: 'TDLean.Constructive.Cx.norm_ofR_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ofR_mul

/-- info: 'TDLean.Constructive.Cx.dbound_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dbound_mono

/-- info: 'TDLean.Constructive.Cx.lamT_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamT_le

/-- info: 'TDLean.Constructive.Cx.lamT_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamT_bound

/-- info: 'TDLean.Constructive.Cx.div_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.div_collapse

/-- info: 'TDLean.Constructive.Cx.lam_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_term

/-- info: 'TDLean.Constructive.Cx.cond_congr0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cond_congr0

/-- info: 'TDLean.Constructive.Cx.conv_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_term

/-- info: 'TDLean.Constructive.Cx.conv_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_inner

/-- info: 'TDLean.Constructive.Cx.cond_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cond_ofR

/-- info: 'TDLean.Constructive.Cx.esum_ofR_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_ofR_mul

/-- info: 'TDLean.Constructive.Cx.conv_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_eq

/-- info: 'TDLean.Constructive.Cx.conv_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_bound

/-- info: 'TDLean.Constructive.Cx.Lam_zeta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.Lam_zeta
