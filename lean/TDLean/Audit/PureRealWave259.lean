/-
  TDLean.Audit.PureRealWave259 -- axiom guards for: PureReal H219 (CHardyFin308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CHardyFin308

/-! ### PureReal H219 (CHardyFin308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.zInv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zInv

/-- info: 'TDLean.PureReal.C.zZero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zZero

/-- info: 'TDLean.PureReal.C.zeta_line_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_line_zero

/-- info: 'TDLean.PureReal.C.zeta_line_zero_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zeta_line_zero_uc

/-- info: 'TDLean.PureReal.C.HZ_nn_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HZ_nn_of

/-- info: 'TDLean.PureReal.C.HZ_np_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.HZ_np_of

/-- info: 'TDLean.PureReal.C.qlt_sub_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qlt_sub_pos

/-- info: 'TDLean.PureReal.C.zero_between' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero_between
