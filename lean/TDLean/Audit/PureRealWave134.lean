/-
  TDLean.Audit.PureRealWave134 -- axiom guards for: H94: CCoefLow.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CCoefLow

/-! ### H94: CCoefLow

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.firstIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.firstIdx

/-- info: 'TDLean.PureReal.C.firstIdx_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.firstIdx_le

/-- info: 'TDLean.PureReal.C.le_zero_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_zero_eq

/-- info: 'TDLean.PureReal.C.eq_succ_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eq_succ_of

/-- info: 'TDLean.PureReal.C.firstIdx_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.firstIdx_spec

/-- info: 'TDLean.PureReal.C.ex_of_not_all' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ex_of_not_all

/-- info: 'TDLean.PureReal.C.cP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cP

/-- info: 'TDLean.PureReal.C.cIdx' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cIdx

/-- info: 'TDLean.PureReal.C.cP_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cP_eqv

/-- info: 'TDLean.PureReal.C.cK_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cK_lt

/-- info: 'TDLean.PureReal.C.cK_contra' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cK_contra

/-- info: 'TDLean.PureReal.C.fsum_le_const' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.fsum_le_const

/-- info: 'TDLean.PureReal.C.split_algL' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.split_algL

/-- info: 'TDLean.PureReal.C.split_algR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.split_algR

/-- info: 'TDLean.PureReal.C.norm_split_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_split_le

/-- info: 'TDLean.PureReal.C.coef_low' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.coef_low
