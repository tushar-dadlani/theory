/-
  TDLean.Audit.PureRealWave403 -- axiom guards for: PureReal H303 (CSideRe308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideRe308

/-! ### PureReal H303 (CSideRe308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.wF1_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wF1_re

/-- info: 'TDLean.PureReal.C.side_re_ibp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_re_ibp
