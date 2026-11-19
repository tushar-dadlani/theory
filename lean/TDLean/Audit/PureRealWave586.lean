/-
  TDLean.Audit.PureRealWave586 -- axiom guards for: move 12, PFp.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PFp

/-! ### move 12, PFp

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.DF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF

/-- info: 'TDLean.PureReal.Fp.FE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.FE

/-- info: 'TDLean.PureReal.Fp.fe_of_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fe_of_eq

/-- info: 'TDLean.PureReal.Fp.fe_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fe_refl

/-- info: 'TDLean.PureReal.Fp.fe_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fe_symm

/-- info: 'TDLean.PureReal.Fp.fe_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fe_trans

/-- info: 'TDLean.PureReal.Fp.fe_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fe_add

/-- info: 'TDLean.PureReal.Fp.fe_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fe_mul

/-- info: 'TDLean.PureReal.Fp.fpCR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fpCR

/-- info: 'TDLean.PureReal.Fp.nc_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.nc_eq

/-- info: 'TDLean.PureReal.Fp.char_p' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.char_p

/-- info: 'TDLean.PureReal.Fp.dstep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.dstep

/-- info: 'TDLean.PureReal.Fp.dm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.dm

/-- info: 'TDLean.PureReal.Fp.dstep_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.dstep_spec

/-- info: 'TDLean.PureReal.Fp.dm_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.dm_spec

/-- info: 'TDLean.PureReal.Fp.red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.red

/-- info: 'TDLean.PureReal.Fp.red_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.red_lt

/-- info: 'TDLean.PureReal.Fp.fe_red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fe_red

/-- info: 'TDLean.PureReal.Fp.zero_of_dvd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.zero_of_dvd

/-- info: 'TDLean.PureReal.Fp.dvd_of_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.dvd_of_zero

/-- info: 'TDLean.PureReal.Fp.eq_zero_of_dvd_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.eq_zero_of_dvd_lt

/-- info: 'TDLean.PureReal.Fp.isZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.isZ

/-- info: 'TDLean.PureReal.Fp.isZ_t' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.isZ_t

/-- info: 'TDLean.PureReal.Fp.isZ_f' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.isZ_f

/-- info: 'TDLean.PureReal.Fp.pw_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.pw_one

/-- info: 'TDLean.PureReal.Fp.fermat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fermat

/-- info: 'TDLean.PureReal.Fp.ex_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.ex_le

/-- info: 'TDLean.PureReal.Fp.cancel_aux' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.cancel_aux

/-- info: 'TDLean.PureReal.Fp.cancel_red' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.cancel_red

/-- info: 'TDLean.PureReal.Fp.cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.cancel

/-- info: 'TDLean.PureReal.Fp.fpDF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Fp.fpDF
