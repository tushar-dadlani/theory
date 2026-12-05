/-
  TDLean.Audit.HeckeC3QWave1 -- axiom guards for route C in CxQ (HeckeC3Transfer, HeckeC3Norm): the transport
  Cx -> CxQ (finite sums, kc, zeta = e(1/p), zeta^p = 1, kappa(0) = 1), the normalised table
  eT = p/((1-i) Phi) * L_g(beta), (K') from kg_c1b, (Dist) from dist_Dp/dist_Dpb, 2e(0,0) = 1+i from (K') at
  a = 0 and (Dist), and sixteen_dvd_birch_analytic -- exactly `[propext, Quot.sound]`.

  A separate module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Millennium.HeckeC3Norm

/-! Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Millennium.HeckeC3Transfer.mk_sub'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.mk_sub'

/-- info: 'TDLean.Millennium.HeckeC3Transfer.mk_esum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.mk_esum

/-- info: 'TDLean.Millennium.HeckeC3Transfer.mk_esum2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.mk_esum2

/-- info: 'TDLean.Millennium.HeckeC3Transfer.eq_of_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.eq_of_eqv

/-- info: 'TDLean.Millennium.HeckeC3Transfer.mk_gZ41_kc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.mk_gZ41_kc

/-- info: 'TDLean.Millennium.HeckeC3Transfer.kappa_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.kappa_zero

/-- info: 'TDLean.Millennium.HeckeC3Transfer.kc_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.kc_zero

/-- info: 'TDLean.Millennium.HeckeC3Transfer.zeta_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.zeta_pow

/-- info: 'TDLean.Millennium.HeckeC3Transfer.zeta_pow_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.zeta_pow_p

/-- info: 'TDLean.Millennium.HeckeC3Transfer.mk_phC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Transfer.mk_phC

/-- info: 'TDLean.Millennium.HeckeC3Norm.phAp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.phAp

/-- info: 'TDLean.Millennium.HeckeC3Norm.Phi_mul_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.Phi_mul_inv

/-- info: 'TDLean.Millennium.HeckeC3Norm.cN_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.cN_spec

/-- info: 'TDLean.Millennium.HeckeC3Norm.rsum2_const' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.rsum2_const

/-- info: 'TDLean.Millennium.HeckeC3Norm.hK_eT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.hK_eT

/-- info: 'TDLean.Millennium.HeckeC3Norm.hDp_eT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.hDp_eT

/-- info: 'TDLean.Millennium.HeckeC3Norm.hDpb_eT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.hDpb_eT

/-- info: 'TDLean.Millennium.HeckeC3Norm.h2e_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.h2e_of

/-- info: 'TDLean.Millennium.HeckeC3Norm.c_ndvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.c_ndvd

/-- info: 'TDLean.Millennium.HeckeC3Norm.h2e_eT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.h2e_eT

/-- info: 'TDLean.Millennium.HeckeC3Norm.zeta_pow_p'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.zeta_pow_p'

/-- info: 'TDLean.Millennium.HeckeC3Norm.sixteen_dvd_birch_signed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.sixteen_dvd_birch_signed

/-- info: 'TDLean.Millennium.HeckeC3Norm.sixteen_dvd_birch_analytic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.sixteen_dvd_birch_analytic

/-- info: 'TDLean.Millennium.HeckeC3Norm.p_mul_L00' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3Norm.p_mul_L00
