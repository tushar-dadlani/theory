/-
  TDLean.Audit.ConstructiveWave934 -- axiom guards for: piecewise-linear test functions with rational knots, their spectral weights, |f̂|² ≥ 0 on the real line (PWL, PWL.spec, PWL.re_nonneg); Move 11

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxPWLClass

/-! ### W934

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.pwlPr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwlPr

/-- info: 'TDLean.Constructive.Cx.pwlS0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwlS0

/-- info: 'TDLean.Constructive.Cx.pwlS1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwlS1

/-- info: 'TDLean.Constructive.Cx.pwlS2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwlS2

/-- info: 'TDLean.Constructive.Cx.pwlSq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwlSq

/-- info: 'TDLean.Constructive.Cx.pwl_cq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_cq

/-- info: 'TDLean.Constructive.Cx.pwl_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_sq

/-- info: 'TDLean.Constructive.Cx.spM2_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM2_app

/-- info: 'TDLean.Constructive.Cx.spM0_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM0_app

/-- info: 'TDLean.Constructive.Cx.spXs_app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spXs_app

/-- info: 'TDLean.Constructive.Cx.spM2_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM2_row

/-- info: 'TDLean.Constructive.Cx.pwl_m2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_m2

/-- info: 'TDLean.Constructive.Cx.spM0_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spM0_row

/-- info: 'TDLean.Constructive.Cx.pwl_m0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_m0

/-- info: 'TDLean.Constructive.Cx.pwlEp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwlEp

/-- info: 'TDLean.Constructive.Cx.pwlEm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwlEm

/-- info: 'TDLean.Constructive.Cx.pwl_expd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_expd

/-- info: 'TDLean.Constructive.Cx.pwl_expd'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_expd'

/-- info: 'TDLean.Constructive.Cx.pwl_exppm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_exppm

/-- info: 'TDLean.Constructive.Cx.spXs_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.spXs_row

/-- info: 'TDLean.Constructive.Cx.pwl_xs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_xs

/-- info: 'TDLean.Constructive.Cx.pwl_z4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_z4

/-- info: 'TDLean.Constructive.Cx.PWL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL

/-- info: 'TDLean.Constructive.Cx.pwl_m2_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_m2_zero

/-- info: 'TDLean.Constructive.Cx.PWL.spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.spec

/-- info: 'TDLean.Constructive.Cx.PWL.z4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.z4

/-- info: 'TDLean.Constructive.Cx.pwl_freq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_freq

/-- info: 'TDLean.Constructive.Cx.PWL.freq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.freq

/-- info: 'TDLean.Constructive.Cx.pwl_nsq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_nsq

/-- info: 'TDLean.Constructive.Cx.pwl_conj_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_conj_exp

/-- info: 'TDLean.Constructive.Cx.pwl_conj_ofR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_conj_ofR

/-- info: 'TDLean.Constructive.Cx.pwl_argc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_argc

/-- info: 'TDLean.Constructive.Cx.pwl_em_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_em_conj

/-- info: 'TDLean.Constructive.Cx.PWL.re_x4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.re_x4

/-- info: 'TDLean.Constructive.Cx.pwl_sq_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_sq_ge

/-- info: 'TDLean.Constructive.Cx.PWL.re_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.re_off

/-- info: 'TDLean.Constructive.Cx.pwl_q3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_q3

/-- info: 'TDLean.Constructive.Cx.pwl_re_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_re_step

/-- info: 'TDLean.Constructive.Cx.pwl_ent_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pwl_ent_nn

/-- info: 'TDLean.Constructive.Cx.PWL.re_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.PWL.re_nonneg
