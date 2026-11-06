/-
  TDLean.Audit.PureRealWave42 -- axiom guards for: H4: complex integrals over intervals.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CIntegral

/-! ### H4: complex integrals over intervals

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.sumR_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_add

/-- info: 'TDLean.PureReal.R.sumR_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_neg

/-- info: 'TDLean.PureReal.R.sumR_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.sumR_smul

/-- info: 'TDLean.PureReal.R.r4'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.r4'

/-- info: 'TDLean.PureReal.R.IsIntegralOn_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.IsIntegralOn_congr

/-- info: 'TDLean.PureReal.R.IsIntegralOn_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.IsIntegralOn_add

/-- info: 'TDLean.PureReal.R.IsIntegralOn_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.IsIntegralOn_neg

/-- info: 'TDLean.PureReal.R.IsIntegralOn_smul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.IsIntegralOn_smul

/-- info: 'TDLean.PureReal.C.abs_re_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_re_le

/-- info: 'TDLean.PureReal.C.abs_im_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_im_le

/-- info: 'TDLean.PureReal.C.UC01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.UC01

/-- info: 'TDLean.PureReal.C.reUC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.reUC

/-- info: 'TDLean.PureReal.C.imUC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.imUC

/-- info: 'TDLean.PureReal.C.q_abs0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_abs0

/-- info: 'TDLean.PureReal.C.q_abs1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_abs1

/-- info: 'TDLean.PureReal.C.int01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01

/-- info: 'TDLean.PureReal.C.int01_of_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01_of_spec

/-- info: 'TDLean.PureReal.C.int01_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01_congr

/-- info: 'TDLean.PureReal.C.int01_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01_add

/-- info: 'TDLean.PureReal.C.int01_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01_neg

/-- info: 'TDLean.PureReal.C.int01_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01_cmul

/-- info: 'TDLean.PureReal.C.int01_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01_bound

/-- info: 'TDLean.PureReal.C.HasDerivR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivR

/-- info: 'TDLean.PureReal.C.int01_ftc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.int01_ftc

/-- info: 'TDLean.PureReal.C.UCI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.UCI

/-- info: 'TDLean.PureReal.C.reUCI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.reUCI

/-- info: 'TDLean.PureReal.C.imUCI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.imUCI

/-- info: 'TDLean.PureReal.C.intI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI

/-- info: 'TDLean.PureReal.C.intI_of_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_of_spec

/-- info: 'TDLean.PureReal.C.intI_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_congr

/-- info: 'TDLean.PureReal.C.intI_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_add

/-- info: 'TDLean.PureReal.C.intI_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_neg

/-- info: 'TDLean.PureReal.C.intI_cmul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_cmul

/-- info: 'TDLean.PureReal.C.intI_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_bound

/-- info: 'TDLean.PureReal.C.intI_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_split

/-- info: 'TDLean.PureReal.C.HasDerivRM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HasDerivRM

/-- info: 'TDLean.PureReal.C.intI_ftc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.intI_ftc
