/-
  TDLean.Audit.PureRealWave405 -- axiom guards for: PureReal H305 (CSideVRe308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideVRe308

/-! ### PureReal H305 (CSideVRe308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.wF1cI_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wF1cI_re

/-- info: 'TDLean.PureReal.C.sideV_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.sideV_re

/-- info: 'TDLean.PureReal.C.corner_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.corner_eqv

/-- info: 'TDLean.PureReal.C.wind1_re' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.wind1_re
