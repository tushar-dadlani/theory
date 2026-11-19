/-
  TDLean.Audit.PureRealWave584 -- axiom guards for: move 12, PPoly.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PPoly

/-! ### move 12, PPoly

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.CR.coeff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.coeff

/-- info: 'TDLean.PureReal.CR.PE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.PE

/-- info: 'TDLean.PureReal.CR.pe_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_refl

/-- info: 'TDLean.PureReal.CR.pe_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_symm

/-- info: 'TDLean.PureReal.CR.pe_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_trans

/-- info: 'TDLean.PureReal.CR.pe_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_cons

/-- info: 'TDLean.PureReal.CR.pe_head' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_head

/-- info: 'TDLean.PureReal.CR.pe_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_tail

/-- info: 'TDLean.PureReal.CR.pe_nil_head' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_nil_head

/-- info: 'TDLean.PureReal.CR.pe_nil_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_nil_tail

/-- info: 'TDLean.PureReal.CR.pe_nil_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pe_nil_cons

/-- info: 'TDLean.PureReal.CR.padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.padd

/-- info: 'TDLean.PureReal.CR.pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pneg

/-- info: 'TDLean.PureReal.CR.smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.smul

/-- info: 'TDLean.PureReal.CR.xsh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.xsh

/-- info: 'TDLean.PureReal.CR.coeff_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.coeff_padd

/-- info: 'TDLean.PureReal.CR.coeff_pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.coeff_pneg

/-- info: 'TDLean.PureReal.CR.coeff_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.coeff_smul

/-- info: 'TDLean.PureReal.CR.coeff_xsh_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.coeff_xsh_zero

/-- info: 'TDLean.PureReal.CR.coeff_xsh_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.coeff_xsh_succ

/-- info: 'TDLean.PureReal.CR.padd_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.padd_resp

/-- info: 'TDLean.PureReal.CR.pneg_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pneg_resp

/-- info: 'TDLean.PureReal.CR.smul_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.smul_resp

/-- info: 'TDLean.PureReal.CR.xsh_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.xsh_resp

/-- info: 'TDLean.PureReal.CR.padd_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.padd_assoc

/-- info: 'TDLean.PureReal.CR.padd_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.padd_comm

/-- info: 'TDLean.PureReal.CR.padd_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.padd_neg

/-- info: 'TDLean.PureReal.CR.padd_nil_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.padd_nil_r

/-- info: 'TDLean.PureReal.CR.padd_left_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.padd_left_comm

/-- info: 'TDLean.PureReal.CR.padd4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.padd4

/-- info: 'TDLean.PureReal.CR.smul_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.smul_padd

/-- info: 'TDLean.PureReal.CR.add_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.add_smul

/-- info: 'TDLean.PureReal.CR.smul_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.smul_smul

/-- info: 'TDLean.PureReal.CR.smul_zero_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.smul_zero_c

/-- info: 'TDLean.PureReal.CR.smul_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.smul_one

/-- info: 'TDLean.PureReal.CR.smul_of_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.smul_of_nil

/-- info: 'TDLean.PureReal.CR.xsh_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.xsh_padd

/-- info: 'TDLean.PureReal.CR.smul_xsh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.smul_xsh

/-- info: 'TDLean.PureReal.CR.xsh_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.xsh_nil

/-- info: 'TDLean.PureReal.CR.xsh_of_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.xsh_of_nil

/-- info: 'TDLean.PureReal.CR.cons_padd_xsh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cons_padd_xsh

/-- info: 'TDLean.PureReal.CR.pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul

/-- info: 'TDLean.PureReal.CR.pmul_nil_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_nil_r

/-- info: 'TDLean.PureReal.CR.pmul_zero_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_zero_l

/-- info: 'TDLean.PureReal.CR.pmul_resp_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_resp_l

/-- info: 'TDLean.PureReal.CR.pmul_resp_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_resp_r

/-- info: 'TDLean.PureReal.CR.pmul_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_resp

/-- info: 'TDLean.PureReal.CR.pmul_padd_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_padd_r

/-- info: 'TDLean.PureReal.CR.pmul_padd_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_padd_l

/-- info: 'TDLean.PureReal.CR.pmul_smul_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_smul_l

/-- info: 'TDLean.PureReal.CR.pmul_xsh_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_xsh_l

/-- info: 'TDLean.PureReal.CR.pmul_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_assoc

/-- info: 'TDLean.PureReal.CR.pmul_cons_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_cons_r

/-- info: 'TDLean.PureReal.CR.pmul_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_comm

/-- info: 'TDLean.PureReal.CR.pmul_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pmul_one

/-- info: 'TDLean.PureReal.CR.polyCR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.polyCR

/-- info: 'TDLean.PureReal.CR.pX' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pX

/-- info: 'TDLean.PureReal.CR.pC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.pC

/-- info: 'TDLean.PureReal.CR.peval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval

/-- info: 'TDLean.PureReal.CR.peval_of_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_of_nil

/-- info: 'TDLean.PureReal.CR.peval_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_resp

/-- info: 'TDLean.PureReal.CR.peval_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_padd

/-- info: 'TDLean.PureReal.CR.peval_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_smul

/-- info: 'TDLean.PureReal.CR.peval_xsh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_xsh

/-- info: 'TDLean.PureReal.CR.peval_pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_pneg

/-- info: 'TDLean.PureReal.CR.peval_pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_pmul

/-- info: 'TDLean.PureReal.CR.peval_pX' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_pX

/-- info: 'TDLean.PureReal.CR.peval_pC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_pC
