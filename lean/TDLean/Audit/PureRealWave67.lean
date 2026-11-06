/-
  TDLean.Audit.PureRealWave67 -- axiom guards for: H29: termwise differentiation.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTermwise

/-! ### H29: termwise differentiation

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Q.steps_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Q.steps_eqv

/-- info: 'TDLean.PureReal.R.abs_mul_ofQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.abs_mul_ofQ

/-- info: 'TDLean.PureReal.R.integral_abs_le_R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.integral_abs_le_R

/-- info: 'TDLean.PureReal.C.tsplit_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tsplit_algL

/-- info: 'TDLean.PureReal.C.tsplit_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tsplit_algR

/-- info: 'TDLean.PureReal.C.tsplit_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tsplit_alg

/-- info: 'TDLean.PureReal.C.tstep_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tstep_algL

/-- info: 'TDLean.PureReal.C.tstep_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tstep_algR

/-- info: 'TDLean.PureReal.C.tstep_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tstep_alg

/-- info: 'TDLean.PureReal.C.intI_bound_R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_bound_R

/-- info: 'TDLean.PureReal.C.norm_ofR_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_ofR_sub

/-- info: 'TDLean.PureReal.C.clamp01_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.clamp01_abs

/-- info: 'TDLean.PureReal.C.uc_of_hasDerivR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.uc_of_hasDerivR

/-- info: 'TDLean.PureReal.C.dLim' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim

/-- info: 'TDLean.PureReal.C.dLim_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_spec

/-- info: 'TDLean.PureReal.C.rpow_zero_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpow_zero_eqv

/-- info: 'TDLean.PureReal.C.dsum_le_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_le_real

/-- info: 'TDLean.PureReal.C.dsum_le_real'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_le_real'

/-- info: 'TDLean.PureReal.C.dsum_trem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dsum_trem

/-- info: 'TDLean.PureReal.C.sF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sF

/-- info: 'TDLean.PureReal.C.sF'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sF'

/-- info: 'TDLean.PureReal.C.series_rem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.series_rem

/-- info: 'TDLean.PureReal.C.series_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.series_hasDeriv
