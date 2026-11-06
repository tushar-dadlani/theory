/-
  TDLean.Audit.PureRealWave48 -- axiom guards for: H10: termwise differentiation of power series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSeriesDeriv

/-! ### H10: termwise differentiation of power series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.nat_mul_pow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_mul_pow

/-- info: 'TDLean.PureReal.nat_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.nat_step

/-- info: 'TDLean.PureReal.C.natC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.natC

/-- info: 'TDLean.PureReal.C.n1_natC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.n1_natC

/-- info: 'TDLean.PureReal.C.natC_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.natC_succ

/-- info: 'TDLean.PureReal.C.powRem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.powRem

/-- info: 'TDLean.PureReal.C.prRecL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.prRecL

/-- info: 'TDLean.PureReal.C.prRecR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.prRecR

/-- info: 'TDLean.PureReal.C.powRem_rec_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.powRem_rec_alg

/-- info: 'TDLean.PureReal.C.powRem_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.powRem_succ

/-- info: 'TDLean.PureReal.C.prZeroL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.prZeroL

/-- info: 'TDLean.PureReal.C.powRem_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.powRem_zero

/-- info: 'TDLean.PureReal.C.sq_nonneg_n1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sq_nonneg_n1

/-- info: 'TDLean.PureReal.C.powRem_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.powRem_bound

/-- info: 'TDLean.PureReal.C.dCoeffs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dCoeffs

/-- info: 'TDLean.PureReal.C.psumRem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumRem

/-- info: 'TDLean.PureReal.C.dstepL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dstepL

/-- info: 'TDLean.PureReal.C.dstepR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dstepR

/-- info: 'TDLean.PureReal.C.dstep_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dstep_alg

/-- info: 'TDLean.PureReal.C.dbaseL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dbaseL

/-- info: 'TDLean.PureReal.C.dbaseR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dbaseR

/-- info: 'TDLean.PureReal.C.dbase_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dbase_alg

/-- info: 'TDLean.PureReal.C.psumRem_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumRem_zero

/-- info: 'TDLean.PureReal.C.psumRem_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumRem_succ

/-- info: 'TDLean.PureReal.C.rem_term' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rem_term

/-- info: 'TDLean.PureReal.C.psumRem_bound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psumRem_bound

/-- info: 'TDLean.PureReal.C.dCoeffs_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dCoeffs_exp

/-- info: 'TDLean.PureReal.C.remSplitL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remSplitL

/-- info: 'TDLean.PureReal.C.remSplitR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.remSplitR

/-- info: 'TDLean.PureReal.C.rem_split_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rem_split_alg

/-- info: 'TDLean.PureReal.C.psum_rem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum_rem

/-- info: 'TDLean.PureReal.C.psum_hasDeriv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.psum_hasDeriv
