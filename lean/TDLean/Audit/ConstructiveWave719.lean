/-
  TDLean.Audit.ConstructiveWave719 -- axiom guards for: sharp Turing sides 2, the Poisson bound along a segment (W719).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxSegPoisson

/-! ### W719

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.R.HasDerivIQ.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.HasDerivIQ.add

/-- info: 'TDLean.Constructive.Cx.R.HasDerivIQ.cmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.HasDerivIQ.cmul

/-- info: 'TDLean.Constructive.Cx.R.HasDerivIQ.congrF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.HasDerivIQ.congrF

/-- info: 'TDLean.Constructive.Cx.pw_mq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pw_mq_le

/-- info: 'TDLean.Constructive.Cx.abs_pw_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_pw_le

/-- info: 'TDLean.Constructive.Cx.R.hasDerivIQ_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.hasDerivIQ_mono

/-- info: 'TDLean.Constructive.Cx.rpI_respects' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpI_respects

/-- info: 'TDLean.Constructive.Cx.R.hasDerivIQ_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.hasDerivIQ_zero

/-- info: 'TDLean.Constructive.Cx.R.hasDerivIQ_rpI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.hasDerivIQ_rpI

/-- info: 'TDLean.Constructive.Cx.integral_rpP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.integral_rpP

/-- info: 'TDLean.Constructive.Cx.abs_betw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_betw

/-- info: 'TDLean.Constructive.Cx.fin_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.fin_bound

/-- info: 'TDLean.Constructive.Cx.integral_rpP'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.integral_rpP'

/-- info: 'TDLean.Constructive.Cx.rpw_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rpw_unit

/-- info: 'TDLean.Constructive.Cx.re_poly_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_poly_real

/-- info: 'TDLean.Constructive.Cx.seg_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_term

/-- info: 'TDLean.Constructive.Cx.seg_int_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_int_re

/-- info: 'TDLean.Constructive.Cx.seg_poisson' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.seg_poisson

/-- info: 'TDLean.Constructive.Cx.swKc_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.swKc_re_le
