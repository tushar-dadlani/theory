/-
  TDLean.Audit.ConstructiveWave813 -- axiom guards for: one chain step of Hurwitz centres for ξ and the chain toward a target (zc_xstep, zc_chain); follow-up 6e (d)

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZCertStep

/-! ### W813

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.zcClamp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcClamp

/-- info: 'TDLean.Constructive.Cx.zc_cert' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_cert

/-- info: 'TDLean.Constructive.Cx.zc_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_nn

/-- info: 'TDLean.Constructive.Cx.zc_step1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_step1

/-- info: 'TDLean.Constructive.Cx.zc_clamp_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_clamp_abs

/-- info: 'TDLean.Constructive.Cx.qCeil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.qCeil

/-- info: 'TDLean.Constructive.Cx.le_qCeil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.le_qCeil

/-- info: 'TDLean.Constructive.Cx.zcBall' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcBall

/-- info: 'TDLean.Constructive.Cx.xiHur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.xiHur

/-- info: 'TDLean.Constructive.Cx.zh0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zh0

/-- info: 'TDLean.Constructive.Cx.ze0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ze0

/-- info: 'TDLean.Constructive.Cx.zcD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zcD

/-- info: 'TDLean.Constructive.Cx.zc_ctr_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_ctr_eqv

/-- info: 'TDLean.Constructive.Cx.zc_span' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_span

/-- info: 'TDLean.Constructive.Cx.zc_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_win

/-- info: 'TDLean.Constructive.Cx.zc_xstep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_xstep

/-- info: 'TDLean.Constructive.Cx.zc_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zc_chain
