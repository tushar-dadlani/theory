/-
  TDLean.Audit.PureRealWave427 -- axiom guards for: PureReal H327 (CTuringList308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringList308

/-! ### PureReal H327 (CTuringList308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.sumH' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sumH

/-- info: 'TDLean.PureReal.C.sumZ_im' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sumZ_im

/-- info: 'TDLean.PureReal.C.c2pi_mul_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.c2pi_mul_re
