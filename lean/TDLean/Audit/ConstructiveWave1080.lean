/-
  TDLean.Audit.ConstructiveWave1080 -- axiom guards for: a division-free double-integral form of the Turán difference for truncated kernels (jW, jt_trunc); Move 15

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxJgTur1

/-! ### W1080

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.jtHU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jtHU

/-- info: 'TDLean.Constructive.Cx.jtHD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jtHD

/-- info: 'TDLean.Constructive.Cx.jt_hint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_hint

/-- info: 'TDLean.Constructive.Cx.jtQU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jtQU

/-- info: 'TDLean.Constructive.Cx.jtQD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jtQD

/-- info: 'TDLean.Constructive.Cx.jt_qint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_qint

/-- info: 'TDLean.Constructive.Cx.jSP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jSP

/-- info: 'TDLean.Constructive.Cx.jSQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jSQ

/-- info: 'TDLean.Constructive.Cx.jBP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jBP

/-- info: 'TDLean.Constructive.Cx.jBQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jBQ

/-- info: 'TDLean.Constructive.Cx.jt_SP_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_SP_int

/-- info: 'TDLean.Constructive.Cx.jt_SQ_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_SQ_int

/-- info: 'TDLean.Constructive.Cx.jP0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jP0

/-- info: 'TDLean.Constructive.Cx.jP1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jP1

/-- info: 'TDLean.Constructive.Cx.jW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jW

/-- info: 'TDLean.Constructive.Cx.jh1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jh1

/-- info: 'TDLean.Constructive.Cx.jωt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jωt

/-- info: 'TDLean.Constructive.Cx.jΩ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jΩ

/-- info: 'TDLean.Constructive.Cx.jt_re_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_re_mul

/-- info: 'TDLean.Constructive.Cx.jt_pwF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_pwF

/-- info: 'TDLean.Constructive.Cx.jt_p2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_p2_alg

/-- info: 'TDLean.Constructive.Cx.jt_p3_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_p3_alg

/-- info: 'TDLean.Constructive.Cx.jt_pwH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_pwH

/-- info: 'TDLean.Constructive.Cx.jt_pwQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_pwQ

/-- info: 'TDLean.Constructive.Cx.jt_padd_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_padd_alg

/-- info: 'TDLean.Constructive.Cx.jt_dsum_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_dsum_p

/-- info: 'TDLean.Constructive.Cx.jt_reSP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_reSP

/-- info: 'TDLean.Constructive.Cx.jt_reSQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_reSQ

/-- info: 'TDLean.Constructive.Cx.jt_reω' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_reω

/-- info: 'TDLean.Constructive.Cx.jt_sub_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_sub_alg

/-- info: 'TDLean.Constructive.Cx.jt_hint_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_hint_mono

/-- info: 'TDLean.Constructive.Cx.jt_lin4_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_lin4_ge

/-- info: 'TDLean.Constructive.Cx.jt_l1_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_l1_alg

/-- info: 'TDLean.Constructive.Cx.jt_sl_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_sl_alg

/-- info: 'TDLean.Constructive.Cx.jt_re4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_re4

/-- info: 'TDLean.Constructive.Cx.jL1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jL1

/-- info: 'TDLean.Constructive.Cx.jt_inner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_inner

/-- info: 'TDLean.Constructive.Cx.jt_l2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_l2_alg

/-- info: 'TDLean.Constructive.Cx.jt_sl2_alg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_sl2_alg

/-- info: 'TDLean.Constructive.Cx.jt_trunc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.jt_trunc
