/-
  TDLean.Audit.PureRealWave446 -- axiom guards for: PureReal H346 (CCritClose308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CCritClose308

/-! ### PureReal H346 (CCritClose308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.ccritc_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ccritc_re1

/-- info: 'TDLean.PureReal.C.crit_closeG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.crit_closeG
