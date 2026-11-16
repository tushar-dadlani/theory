/-
  TDLean.Audit.PureRealWave327 -- axiom guards for: PureReal H280 (CRHPrep308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRHPrep308

/-! ### PureReal H280 (CRHPrep308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.rhp_zetaC_eqv2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rhp_zetaC_eqv2

/-- info: 'TDLean.PureReal.C.zre_num_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zre_num_of

/-- info: 'TDLean.PureReal.C.zre154' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zre154

/-- info: 'TDLean.PureReal.C.zre172' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zre172

/-- info: 'TDLean.PureReal.C.rhp_le_two_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rhp_le_two_succ

/-- info: 'TDLean.PureReal.C.hnz_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hnz_of
