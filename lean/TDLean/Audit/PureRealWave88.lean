/-
  TDLean.Audit.PureRealWave88 -- axiom guards for: H48: CLogHolo.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLogHolo

/-! ### H48: CLogHolo

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.le_by_cases' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.le_by_cases

/-- info: 'TDLean.PureReal.R.exp_neg_le_eB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_neg_le_eB

/-- info: 'TDLean.PureReal.R.exp_inv_lip_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_inv_lip_pos

/-- info: 'TDLean.PureReal.R.exp_inv_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_inv_lip

/-- info: 'TDLean.PureReal.R.log_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log_bound

/-- info: 'TDLean.PureReal.R.log_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.log_lip

/-- info: 'TDLean.PureReal.R.clampPB' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.clampPB

/-- info: 'TDLean.PureReal.R.invC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.invC

/-- info: 'TDLean.PureReal.R.mul_invC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.mul_invC

/-- info: 'TDLean.PureReal.R.inv_eq_invC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.inv_eq_invC

/-- info: 'TDLean.PureReal.C.LD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.LD

/-- info: 'TDLean.PureReal.C.lgCc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lgCc

/-- info: 'TDLean.PureReal.C.lgCL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lgCL

/-- info: 'TDLean.PureReal.C.lgCI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lgCI

/-- info: 'TDLean.PureReal.C.lgK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lgK

/-- info: 'TDLean.PureReal.C.abs_re_le_S' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_re_le_S

/-- info: 'TDLean.PureReal.C.abs_im_le_S' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_im_le_S

/-- info: 'TDLean.PureReal.C.prod_diff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.prod_diff

/-- info: 'TDLean.PureReal.C.N_lo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.N_lo

/-- info: 'TDLean.PureReal.C.N_hi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.N_hi

/-- info: 'TDLean.PureReal.C.N_diff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.N_diff
