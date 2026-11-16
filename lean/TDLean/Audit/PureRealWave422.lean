/-
  TDLean.Audit.PureRealWave422 -- axiom guards for: PureReal H322 (CRgtFold308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRgtFold308

/-! ### PureReal H322 (CRgtFold308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.conj_sub_norm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj_sub_norm

/-- info: 'TDLean.PureReal.C.fold_cI_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.fold_cI_alg

/-- info: 'TDLean.PureReal.C.im_neg_conj_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.im_neg_conj_add

/-- info: 'TDLean.PureReal.C.rRgt_fold' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rRgt_fold

/-- info: 'TDLean.PureReal.C.topHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.topHalf

/-- info: 'TDLean.PureReal.C.arctan_zero_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.arctan_zero_im

/-- info: 'TDLean.PureReal.C.bc_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bc_alg

/-- info: 'TDLean.PureReal.C.bottom_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bottom_count
