/-
  TDLean.Audit.ConstructiveWave229 -- axiom guards for: Constructive ladder --
  tools for bounding zeta below near the centre

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZetaLow

/-- info: 'TDLean.Constructive.Cx.R.ge_of_sq_ge_q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.R.ge_of_sq_ge_q

/-- info: 'TDLean.Constructive.Cx.norm_ωpt_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_ωpt_le

/-- info: 'TDLean.Constructive.Cx.eta_mul_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_mul_eqv

/-- info: 'TDLean.Constructive.Cx.norm_eta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.norm_eta

/-- info: 'TDLean.Constructive.Cx.eta_up' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_up

/-- info: 'TDLean.Constructive.Cx.eta_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eta_low

/-- info: 'TDLean.Constructive.Cx.ns_eta' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ns_eta

/-- info: 'TDLean.Constructive.Cx.negabs_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.negabs_le

/-- info: 'TDLean.Constructive.Cx.im_cu1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.im_cu1

/-- info: 'TDLean.Constructive.Cx.re_cu' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.re_cu

/-- info: 'TDLean.Constructive.Cx.box_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_im

/-- info: 'TDLean.Constructive.Cx.box_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_re

/-- info: 'TDLean.Constructive.Cx.box_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.box_norm

/-- info: 'TDLean.Constructive.Cx.g0_sq_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.g0_sq_le

/-- info: 'TDLean.Constructive.Cx.zetaE_centre_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zetaE_centre_low
