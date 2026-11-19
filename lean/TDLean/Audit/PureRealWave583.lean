/-
  TDLean.Audit.PureRealWave583 -- axiom guards for: move 12, PCRing.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PCRing

/-! ### move 12, PCRing

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.vmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.vmul

/-- info: 'TDLean.PureReal.CR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR

/-- info: 'TDLean.PureReal.CR.sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.sub

/-- info: 'TDLean.PureReal.CR.nc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.nc

/-- info: 'TDLean.PureReal.CR.zc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zc

/-- info: 'TDLean.PureReal.CR.resp_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.resp_l

/-- info: 'TDLean.PureReal.CR.resp_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.resp_r

/-- info: 'TDLean.PureReal.CR.mresp_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mresp_l

/-- info: 'TDLean.PureReal.CR.mresp_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mresp_r

/-- info: 'TDLean.PureReal.CR.add_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.add_zero

/-- info: 'TDLean.PureReal.CR.mul_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mul_one

/-- info: 'TDLean.PureReal.CR.add_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.add_mul

/-- info: 'TDLean.PureReal.CR.add_left_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.add_left_comm

/-- info: 'TDLean.PureReal.CR.add4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.add4

/-- info: 'TDLean.PureReal.CR.mul_left_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mul_left_comm

/-- info: 'TDLean.PureReal.CR.mul4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mul4

/-- info: 'TDLean.PureReal.CR.neg_add_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.neg_add_self

/-- info: 'TDLean.PureReal.CR.neg_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.neg_unique

/-- info: 'TDLean.PureReal.CR.neg_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.neg_neg

/-- info: 'TDLean.PureReal.CR.neg_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.neg_zero

/-- info: 'TDLean.PureReal.CR.neg_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.neg_add

/-- info: 'TDLean.PureReal.CR.eq_zero_of_dbl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.eq_zero_of_dbl

/-- info: 'TDLean.PureReal.CR.mul_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mul_zero

/-- info: 'TDLean.PureReal.CR.zero_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zero_mul

/-- info: 'TDLean.PureReal.CR.neg_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.neg_mul

/-- info: 'TDLean.PureReal.CR.mul_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mul_neg

/-- info: 'TDLean.PureReal.CR.nc_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.nc_succ

/-- info: 'TDLean.PureReal.CR.nc_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.nc_add

/-- info: 'TDLean.PureReal.CR.nc_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.nc_mul

/-- info: 'TDLean.PureReal.CR.nc_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.nc_resp

/-- info: 'TDLean.PureReal.CR.zc_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zc_resp

/-- info: 'TDLean.PureReal.CR.zc_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zc_add

/-- info: 'TDLean.PureReal.CR.zc_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zc_neg

/-- info: 'TDLean.PureReal.CR.zc_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zc_mul

/-- info: 'TDLean.PureReal.CR.zc_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zc_zero

/-- info: 'TDLean.PureReal.CR.zc_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zc_one

/-- info: 'TDLean.PureReal.CR.zc_ofNat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zc_ofNat

/-- info: 'TDLean.PureReal.CR.pw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pw

/-- info: 'TDLean.PureReal.CR.pw_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pw_add

/-- info: 'TDLean.PureReal.CR.mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mono

/-- info: 'TDLean.PureReal.CR.mono_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mono_mul

/-- info: 'TDLean.PureReal.CR.mono_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.mono_single

/-- info: 'TDLean.PureReal.CR.tm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.tm

/-- info: 'TDLean.PureReal.CR.evalP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalP

/-- info: 'TDLean.PureReal.CR.merge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.merge

/-- info: 'TDLean.PureReal.CR.zterm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.zterm

/-- info: 'TDLean.PureReal.CR.evalP_ins' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalP_ins

/-- info: 'TDLean.PureReal.CR.evalP_insZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalP_insZ

/-- info: 'TDLean.PureReal.CR.evalP_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalP_padd

/-- info: 'TDLean.PureReal.CR.evalP_pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalP_pneg

/-- info: 'TDLean.PureReal.CR.evalP_pmulT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalP_pmulT

/-- info: 'TDLean.PureReal.CR.evalP_pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalP_pmul

/-- info: 'TDLean.PureReal.CR.evalE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalE

/-- info: 'TDLean.PureReal.CR.evalP_znf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.evalP_znf

/-- info: 'TDLean.PureReal.CR.cring_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cring_sound

/-- info: 'TDLean.PureReal.CR.env' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.env

/-- info: 'TDLean.PureReal.CR.cring_test' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cring_test

/-- info: 'TDLean.PureReal.CR.cring_test2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cring_test2
