/-
  TDLean.Audit.ConstructiveWave737 -- axiom guards for: the upper Turing side in natural logarithms (W737).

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
import TDLean.Constructive.CxZSideHi

/-! ### W737

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.half_log_le_lg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.half_log_le_lg

/-- info: 'TDLean.Constructive.Cx.zUu_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zUu_ge

/-- info: 'TDLean.Constructive.Cx.lg_zUB1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lg_zUB1

/-- info: 'TDLean.Constructive.Cx.zeta_int_hi7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zeta_int_hi7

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
