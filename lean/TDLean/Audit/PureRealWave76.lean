/-
  TDLean.Audit.PureRealWave76 -- axiom guards for: H38: CGammaScale.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGammaScale

/-! ### H38: CGammaScale

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.le_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_cases

/-- info: 'TDLean.PureReal.C.gshift_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gshift_algL

/-- info: 'TDLean.PureReal.C.gshift_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gshift_algR

/-- info: 'TDLean.PureReal.C.gshift_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gshift_alg

/-- info: 'TDLean.PureReal.C.gK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gK

/-- info: 'TDLean.PureReal.C.addq_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.addq_c

/-- info: 'TDLean.PureReal.C.mul3_c' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mul3_c

/-- info: 'TDLean.PureReal.C.gexp_two_sided' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gexp_two_sided

/-- info: 'TDLean.PureReal.C.rexp_le_eB'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rexp_le_eB'

/-- info: 'TDLean.PureReal.C.gu_tdecay' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gu_tdecay

/-- info: 'TDLean.PureReal.C.gu_locuc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gu_locuc

/-- info: 'TDLean.PureReal.C.phiR_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.phiR_uc

/-- info: 'TDLean.PureReal.C.gL_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gL_respects

/-- info: 'TDLean.PureReal.C.gL_refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gL_refl

/-- info: 'TDLean.PureReal.C.Gam_eq_LInt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Gam_eq_LInt

/-- info: 'TDLean.PureReal.C.locuc_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.locuc_congr

/-- info: 'TDLean.PureReal.C.LInt_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LInt_cmul

/-- info: 'TDLean.PureReal.C.gu_shift_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gu_shift_eqv

/-- info: 'TDLean.PureReal.C.Gam_scale' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Gam_scale
