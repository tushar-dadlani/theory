/-
  TDLean.Audit.ConstructiveWave736 -- axiom guards for: the sharp centre of the Poisson–Jensen side bound (W736).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringDec
import TDLean.Constructive.CxTuringAt
import TDLean.Constructive.CxTuringFar
import TDLean.Constructive.CxTuringLogT
import TDLean.Constructive.CxTuringGam
import TDLean.Constructive.CxTuringDom
import TDLean.Constructive.CxTuringBound
import TDLean.Constructive.CxZetaLowSq

/-! ### W736

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.dot_leR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dot_leR

/-- info: 'TDLean.Constructive.Cx.normSq_add_leR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_add_leR

/-- info: 'TDLean.Constructive.Cx.normSq_muT_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_muT_le

/-- info: 'TDLean.Constructive.Cx.rP_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rP_nonneg

/-- info: 'TDLean.Constructive.Cx.rP_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rP_le

/-- info: 'TDLean.Constructive.Cx.normSq_dsum_muT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_dsum_muT

/-- info: 'TDLean.Constructive.Cx.normSq_muSer_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.normSq_muSer_le

/-- info: 'TDLean.Constructive.Cx.zeta_lower_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_lower_sq

/-- info: 'TDLean.Constructive.Cx.zcentreH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcentreH

/-- info: 'TDLean.Constructive.Cx.zmodelH_c0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zmodelH_c0

/-- info: 'TDLean.Constructive.Cx.exp_c1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_c1

/-- info: 'TDLean.Constructive.Cx.p0_cen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.p0_cen

/-- info: 'TDLean.Constructive.Cx.pj_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pj_core

/-- info: 'TDLean.Constructive.Cx.lo_form' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lo_form

/-- info: 'TDLean.Constructive.Cx.zKPJ_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zKPJ_spec

/-- info: 'TDLean.Constructive.Cx.zeta_logint_atPJ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_logint_atPJ

/-- info: 'TDLean.Constructive.Cx.side_zlow_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_zlow_at

/-- info: 'TDLean.Constructive.Cx.side_zlow_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.side_zlow_bd

/-- info: 'TDLean.Constructive.Cx.turing_certify_far0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far0

/-- info: 'TDLean.Constructive.Cx.turing_certify_far_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_far' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_far

/-- info: 'TDLean.Constructive.Cx.turing_certify_logT_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_logT_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_logT

/-- info: 'TDLean.Constructive.Cx.turing_certify_gam_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_gam_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_gam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_gam

/-- info: 'TDLean.Constructive.Cx.turing_certify_dec_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dec_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_dec0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dec0

/-- info: 'TDLean.Constructive.Cx.turing_certify_dom_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dom_at

/-- info: 'TDLean.Constructive.Cx.turing_certify_dom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_dom

/-- info: 'TDLean.Constructive.Cx.turing_moment_logT_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_logT_at

/-- info: 'TDLean.Constructive.Cx.turing_moment_logT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_moment_logT
