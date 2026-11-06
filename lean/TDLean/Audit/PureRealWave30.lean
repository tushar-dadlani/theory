/-
  TDLean.Audit.PureRealWave30 -- axiom guards for: F3: polynomial identities with rational coefficients by normal forms.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.QPoly

/-! ### F3: polynomial identities with rational coefficients by normal forms

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.QP.qpow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qpow

/-- info: 'TDLean.PureReal.QP.qpow_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qpow_add

/-- info: 'TDLean.PureReal.QP.qmono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qmono

/-- info: 'TDLean.PureReal.QP.qmono_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qmono_mul

/-- info: 'TDLean.PureReal.QP.qmono_single' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qmono_single

/-- info: 'TDLean.PureReal.QP.qz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qz

/-- info: 'TDLean.PureReal.QP.eqv_zero_of_qz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.eqv_zero_of_qz

/-- info: 'TDLean.PureReal.QP.QPoly' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.QPoly

/-- info: 'TDLean.PureReal.QP.evalP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.evalP

/-- info: 'TDLean.PureReal.QP.ins' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.ins

/-- info: 'TDLean.PureReal.QP.evalP_ins' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.evalP_ins

/-- info: 'TDLean.PureReal.QP.insZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.insZ

/-- info: 'TDLean.PureReal.QP.evalP_insZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.evalP_insZ

/-- info: 'TDLean.PureReal.QP.padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.padd

/-- info: 'TDLean.PureReal.QP.evalP_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.evalP_padd

/-- info: 'TDLean.PureReal.QP.pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.pneg

/-- info: 'TDLean.PureReal.QP.evalP_pneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.evalP_pneg

/-- info: 'TDLean.PureReal.QP.pmulT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.pmulT

/-- info: 'TDLean.PureReal.QP.evalP_pmulT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.evalP_pmulT

/-- info: 'TDLean.PureReal.QP.pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.pmul

/-- info: 'TDLean.PureReal.QP.evalP_pmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.evalP_pmul

/-- info: 'TDLean.PureReal.QP.noAbs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.noAbs

/-- info: 'TDLean.PureReal.QP.qnf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qnf

/-- info: 'TDLean.PureReal.QP.evalP_qnf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.evalP_qnf

/-- info: 'TDLean.PureReal.QP.isNil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.isNil

/-- info: 'TDLean.PureReal.QP.qcheck' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qcheck

/-- info: 'TDLean.PureReal.QP.qcheck_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.qcheck_sound

/-- info: 'TDLean.PureReal.RE.eqvQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.RE.eqvQ

/-- info: 'TDLean.PureReal.CE.eqvQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.eqvQ

/-- info: 'TDLean.PureReal.QP.memb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.memb

/-- info: 'TDLean.PureReal.QP.partsR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.partsR

/-- info: 'TDLean.PureReal.QP.partsR_toR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.QP.partsR_toR

/-- info: 'TDLean.PureReal.CE.eqvQR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CE.eqvQR
