/-
  TDLean.Audit.MillenniumWave9 -- axiom guards for the choice-free Euler product of `L(E, s)` in
  the Constructive tower (`TDLean/Millennium/BSDEulerCx.lean`), and the generalised divisor-bound
  lemmas of `TDLean/Millennium/BSDSharp.lean`.
-/
import TDLean.Millennium.BSDEulerCx

-- Choice-free: no `Classical.choice` in this file.

/-- info: 'TDLean.Millennium.BSD.CF.cconv_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cconv_step

/-- info: 'TDLean.Millennium.BSD.CF.lsum_delta_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.lsum_delta_left

/-- info: 'TDLean.Millennium.BSD.CF.cR_maj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cR_maj

/-- info: 'TDLean.Millennium.BSD.CF.cF_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cF_bound

/-- info: 'TDLean.Millennium.BSD.CF.zhalf_of_sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.zhalf_of_sharp

/-- info: 'TDLean.Millennium.BSD.CF.rT_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.rT_dbound

/-- info: 'TDLean.Millennium.BSD.CF.fT_dbound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.fT_dbound

/-- info: 'TDLean.Millennium.BSD.CF.fac_rough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.fac_rough

/-- info: 'TDLean.Millennium.BSD.CF.rough_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.rough_zero

/-- info: 'TDLean.Millennium.BSD.CF.eulP_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.eulP_mul

/-- info: 'TDLean.Millennium.BSD.CF.exists_exp_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.exists_exp_pos

/-- info: 'TDLean.Millennium.BSD.CF.rough_coeff_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.rough_coeff_small

/-- info: 'TDLean.Millennium.BSD.CF.rough_dsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.rough_dsum

/-- info: 'TDLean.Millennium.BSD.CF.dlim_tail_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.dlim_tail_R

/-- info: 'TDLean.Millennium.BSD.CF.euler_product' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.euler_product

/-- info: 'TDLean.Millennium.BSD.CF.cF_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.cF_val

/-- info: 'TDLean.Millennium.BSD.CF.dsum_fT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.dsum_fT

/-- info: 'TDLean.Millennium.BSD.CF.fac_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.fac_eq

/-- info: 'TDLean.Millennium.BSD.CF.eulP_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.eulP_eq

/-- info: 'TDLean.Millennium.BSD.CF.euler_product_explicit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.euler_product_explicit

/-- info: 'TDLean.Millennium.BSD.CF.euler_product_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.euler_product_small

/-- info: 'TDLean.Millennium.BSD.CF.mulN_pow_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.mulN_pow_le

/-- info: 'TDLean.Millennium.BSD.CF.key_bound_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.key_bound_gen

/-- info: 'TDLean.Millennium.BSD.CF.dbound_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.CF.dbound_gen
