/-
  TDLean.Audit.PureRealWave257 -- axiom guards for: PureReal H217 (CDirMisc308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CDirMisc308

/-! ### PureReal H217 (CDirMisc308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.conj_add'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj_add'

/-- info: 'TDLean.PureReal.C.conj_mul'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.conj_mul'

/-- info: 'TDLean.PureReal.C.norm_dsum_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_dsum_le

/-- info: 'TDLean.PureReal.C.norm_mul_le2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_mul_le2

/-- info: 'TDLean.PureReal.C.dLim_le_part' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.dLim_le_part

/-- info: 'TDLean.PureReal.C.qsq_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qsq_step

/-- info: 'TDLean.PureReal.C.qsq_tail' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.qsq_tail
