/-
  TDLean.Audit.PureRealWave588 -- axiom guards for: move 12, PSynth.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PSynth

/-! ### move 12, PSynth

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.CR.sub_zero_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.sub_zero_of

/-- info: 'TDLean.PureReal.CR.cp_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cp_add

/-- info: 'TDLean.PureReal.CR.cp_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cp_neg

/-- info: 'TDLean.PureReal.CR.cp_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cp_mul

/-- info: 'TDLean.PureReal.CR.cp_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cp_one

/-- info: 'TDLean.PureReal.CR.cp_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cp_resp

/-- info: 'TDLean.PureReal.CR.cons_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.cons_eq

/-- info: 'TDLean.PureReal.CR.lin_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.lin_eq

/-- info: 'TDLean.PureReal.CR.quo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.quo

/-- info: 'TDLean.PureReal.CR.factor' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.factor

/-- info: 'TDLean.PureReal.CR.peval_lin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.peval_lin

/-- info: 'TDLean.PureReal.CR.factor0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.factor0

/-- info: 'TDLean.PureReal.CR.prodLin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.prodLin

/-- info: 'TDLean.PureReal.CR.lin_TE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.lin_TE

/-- info: 'TDLean.PureReal.CR.prodLin_TE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.prodLin_TE

/-- info: 'TDLean.PureReal.CR.AllV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.AllV

/-- info: 'TDLean.PureReal.CR.AllNe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.AllNe

/-- info: 'TDLean.PureReal.CR.Dist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.Dist

/-- info: 'TDLean.PureReal.CR.allV_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.allV_resp

/-- info: 'TDLean.PureReal.CR.allV_mul_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.allV_mul_l

/-- info: 'TDLean.PureReal.CR.allV_mul_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.allV_mul_r

/-- info: 'TDLean.PureReal.CR.prodLin_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.prodLin_V

/-- info: 'TDLean.PureReal.CR.bez_symm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.bez_symm

/-- info: 'TDLean.PureReal.CR.bez_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.bez_one

/-- info: 'TDLean.PureReal.CR.bez_resp_r' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.bez_resp_r

/-- info: 'TDLean.PureReal.CR.bez_resp_l' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.bez_resp_l

/-- info: 'TDLean.PureReal.CR.bez_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.bez_mul

/-- info: 'TDLean.PureReal.CR.bez_lin_aux' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.bez_lin_aux

/-- info: 'TDLean.PureReal.CR.AllNz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.AllNz

/-- info: 'TDLean.PureReal.DF.bez_lin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.bez_lin

/-- info: 'TDLean.PureReal.DF.bez_prodLin' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.bez_prodLin

/-- info: 'TDLean.PureReal.DF.quo_TE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.quo_TE

/-- info: 'TDLean.PureReal.DF.quoL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.quoL

/-- info: 'TDLean.PureReal.DF.allV_quo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.allV_quo

/-- info: 'TDLean.PureReal.DF.divL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.divL
