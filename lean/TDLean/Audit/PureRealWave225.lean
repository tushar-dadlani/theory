/-
  TDLean.Audit.PureRealWave225 -- axiom guards for: PureReal H185 (CLogRatio308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CLogRatio308

/-! ### PureReal H185 (CLogRatio308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.kk_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.kk_algL

/-- info: 'TDLean.PureReal.C.kk_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.kk_algR

/-- info: 'TDLean.PureReal.C.kk_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.kk_alg

/-- info: 'TDLean.PureReal.C.lr_pr_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lr_pr_algL

/-- info: 'TDLean.PureReal.C.lr_pr_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lr_pr_algR

/-- info: 'TDLean.PureReal.C.lr_pr_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.lr_pr_alg

/-- info: 'TDLean.PureReal.C.ge_inv_of_mul_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ge_inv_of_mul_ge

/-- info: 'TDLean.PureReal.C.apart_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.apart_exp

/-- info: 'TDLean.PureReal.C.log_ratio' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log_ratio

/-- info: 'TDLean.PureReal.C.log_ratio_K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.log_ratio_K
