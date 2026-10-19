/-
  TDLean.Audit.ConstructiveWave154 -- axiom guards for: Constructive ladder --
  the principal logarithm is holomorphic with derivative 1/z.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLogHolo

/-- info: 'TDLean.Constructive.R.arctan_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.arctan_lip

/-- info: 'TDLean.Constructive.R.log_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.log_lip

/-- info: 'TDLean.Constructive.R.mul_invC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.mul_invC

/-- info: 'TDLean.Constructive.R.inv_eq_invC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.R.inv_eq_invC

/-- info: 'TDLean.Constructive.Cx.abs_re_le_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_re_le_S

/-- info: 'TDLean.Constructive.Cx.abs_im_le_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_im_le_S

/-- info: 'TDLean.Constructive.Cx.prod_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.prod_diff

/-- info: 'TDLean.Constructive.Cx.N_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.N_lo

/-- info: 'TDLean.Constructive.Cx.N_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.N_hi

/-- info: 'TDLean.Constructive.Cx.N_diff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.N_diff

/-- info: 'TDLean.Constructive.Cx.lg_re_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_re_lip

/-- info: 'TDLean.Constructive.Cx.lg_im_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_im_lip

/-- info: 'TDLean.Constructive.Cx.lg_lip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_lip

/-- info: 'TDLean.Constructive.Cx.lh_iz_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lh_iz_alg

/-- info: 'TDLean.Constructive.Cx.lh_fin_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lh_fin_alg

/-- info: 'TDLean.Constructive.Cx.lh_ld_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lh_ld_alg

/-- info: 'TDLean.Constructive.Cx.lh_h_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lh_h_alg

/-- info: 'TDLean.Constructive.Cx.lg_hasDeriv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_hasDeriv

/-- info: 'TDLean.Constructive.Cx.lg_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_resp
