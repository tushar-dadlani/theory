/-
  TDLean.Audit.ConstructiveWave219 -- axiom guards for: Constructive ladder --
  2^m-th roots of unity and discrete orthogonality

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxRootsUnity

/-- info: 'TDLean.Constructive.Cx.ru_assoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_assoc

/-- info: 'TDLean.Constructive.Cx.ru_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_sq

/-- info: 'TDLean.Constructive.Cx.ru_fac' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_fac

/-- info: 'TDLean.Constructive.Cx.ru_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_nn

/-- info: 'TDLean.Constructive.Cx.ru_nnn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_nnn

/-- info: 'TDLean.Constructive.Cx.ru_1m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_1m1

/-- info: 'TDLean.Constructive.Cx.ru_conjmul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_conjmul

/-- info: 'TDLean.Constructive.Cx.ru_conj1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_conj1

/-- info: 'TDLean.Constructive.Cx.ru_m1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_m1

/-- info: 'TDLean.Constructive.Cx.ru_rot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ru_rot

/-- info: 'TDLean.Constructive.Cx.pow_addN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_addN

/-- info: 'TDLean.Constructive.Cx.pow_mulN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_mulN

/-- info: 'TDLean.Constructive.Cx.ωm_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωm_sq

/-- info: 'TDLean.Constructive.Cx.ωm_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωm_one

/-- info: 'TDLean.Constructive.Cx.ωm_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωm_half

/-- info: 'TDLean.Constructive.Cx.ωm_period' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωm_period

/-- info: 'TDLean.Constructive.Cx.geo_dbl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.geo_dbl

/-- info: 'TDLean.Constructive.Cx.pow_neg_one_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_neg_one_odd

/-- info: 'TDLean.Constructive.Cx.esum_zero_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_zero_of

/-- info: 'TDLean.Constructive.Cx.dft_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dft_zero

/-- info: 'TDLean.Constructive.Cx.esum_cones' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.esum_cones

/-- info: 'TDLean.Constructive.Cx.pow_one_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pow_one_base

/-- info: 'TDLean.Constructive.Cx.dft_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.dft_full

/-- info: 'TDLean.Constructive.Cx.conj_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conj_pow

/-- info: 'TDLean.Constructive.Cx.conj_ee' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conj_ee

/-- info: 'TDLean.Constructive.Cx.conj_ωm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conj_ωm

/-- info: 'TDLean.Constructive.Cx.conj_ωpow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conj_ωpow

/-- info: 'TDLean.Constructive.Cx.ωpow_re_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωpow_re_le

/-- info: 'TDLean.Constructive.Cx.ωpow_im_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ωpow_im_le
