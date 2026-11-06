/-
  TDLean.Audit.PureRealWave63 -- axiom guards for: H25: zeta as a Dirichlet series.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CZeta

/-! ### H25: zeta as a Dirichlet series

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.R.exp_mul_lnat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.exp_mul_lnat

/-- info: 'TDLean.PureReal.R.rpow_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_small

/-- info: 'TDLean.PureReal.R.rpow_tele'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.R.rpow_tele'

/-- info: 'TDLean.PureReal.C.zsum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zsum

/-- info: 'TDLean.PureReal.C.ZHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ZHalf

/-- info: 'TDLean.PureReal.C.zsum_respects' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zsum_respects

/-- info: 'TDLean.PureReal.C.zterm_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zterm_le

/-- info: 'TDLean.PureReal.C.zeta_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_tail

/-- info: 'TDLean.PureReal.C.zeta_close' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_close

/-- info: 'TDLean.PureReal.C.zμ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zμ

/-- info: 'TDLean.PureReal.C.zeta_err' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_err

/-- info: 'TDLean.PureReal.C.zetaSeq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zetaSeq

/-- info: 'TDLean.PureReal.C.zeta' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta

/-- info: 'TDLean.PureReal.C.zeta_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_spec

/-- info: 'TDLean.PureReal.C.zeta_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_eqv

/-- info: 'TDLean.PureReal.C.rpow_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpow_le_one

/-- info: 'TDLean.PureReal.C.zeta_n1_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_n1_le
