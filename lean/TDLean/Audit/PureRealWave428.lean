/-
  TDLean.Audit.PureRealWave428 -- axiom guards for: PureReal H328 (CMomPartial308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CMomPartial308

/-! ### PureReal H328 (CMomPartial308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.Lv0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Lv0

/-- info: 'TDLean.PureReal.C.mom_partial' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mom_partial

/-- info: 'TDLean.PureReal.C.cmompa_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cmompa_re1

/-- info: 'TDLean.PureReal.C.top_lo_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.top_lo_alg

/-- info: 'TDLean.PureReal.C.sumZ_re_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sumZ_re_top

/-- info: 'TDLean.PureReal.C.mom_partial_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.mom_partial_top
