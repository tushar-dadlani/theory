/-
  TDLean.Audit.PureRealWave140 -- axiom guards for: H100: CPoly.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CPoly

/-! ### H100: CPoly

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.R.lower_seq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.lower_seq

/-- info: 'TDLean.PureReal.C.R.upper_seq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.upper_seq

/-- info: 'TDLean.PureReal.C.R.pw_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.pw_add

/-- info: 'TDLean.PureReal.C.R.pw_ge_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.pw_ge_one

/-- info: 'TDLean.PureReal.C.R.neg_le_abs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.neg_le_abs

/-- info: 'TDLean.PureReal.C.le_bound_mq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_bound_mq

/-- info: 'TDLean.PureReal.C.normSq_le_norm_sq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.normSq_le_norm_sq

/-- info: 'TDLean.PureReal.C.norm_ge_of_normSq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_ge_of_normSq

/-- info: 'TDLean.PureReal.C.norm_sq_le_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_sq_le_two

/-- info: 'TDLean.PureReal.C.peval' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.peval

/-- info: 'TDLean.PureReal.C.padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.padd

/-- info: 'TDLean.PureReal.C.pi1L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pi1L

/-- info: 'TDLean.PureReal.C.pi1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pi1

/-- info: 'TDLean.PureReal.C.pi2L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pi2L

/-- info: 'TDLean.PureReal.C.pi2R' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pi2R

/-- info: 'TDLean.PureReal.C.pi2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pi2

/-- info: 'TDLean.PureReal.C.pi6L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pi6L

/-- info: 'TDLean.PureReal.C.pi6' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pi6

/-- info: 'TDLean.PureReal.C.peval_padd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.peval_padd

/-- info: 'TDLean.PureReal.C.peval_respects_arg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.peval_respects_arg

/-- info: 'TDLean.PureReal.C.pS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pS

/-- info: 'TDLean.PureReal.C.pS_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pS_nonneg

/-- info: 'TDLean.PureReal.C.plip_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.plip_algL

/-- info: 'TDLean.PureReal.C.plip_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.plip_algR

/-- info: 'TDLean.PureReal.C.plip_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.plip_alg

/-- info: 'TDLean.PureReal.C.peval_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.peval_bound

/-- info: 'TDLean.PureReal.C.Lp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lp

/-- info: 'TDLean.PureReal.C.peval_lip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.peval_lip

/-- info: 'TDLean.PureReal.C.pder' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pder

/-- info: 'TDLean.PureReal.C.peval_pder_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.peval_pder_cons

/-- info: 'TDLean.PureReal.C.pdDL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pdDL

/-- info: 'TDLean.PureReal.C.pdDR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pdDR

/-- info: 'TDLean.PureReal.C.pdD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pdD

/-- info: 'TDLean.PureReal.C.pdD0L' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pdD0L

/-- info: 'TDLean.PureReal.C.pdD0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pdD0

/-- info: 'TDLean.PureReal.C.zh_subL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zh_subL

/-- info: 'TDLean.PureReal.C.zh_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zh_sub

/-- info: 'TDLean.PureReal.C.Dc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Dc

/-- info: 'TDLean.PureReal.C.peval_D' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.peval_D
