/-
  TDLean.Audit.PureRealWave266 -- axiom guards for: PureReal H226 (CZetaSegN308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CZetaSegN308

/-! ### PureReal H226 (CZetaSegN308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.R.le_abs_selfZ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.le_abs_selfZ

/-- info: 'TDLean.PureReal.C.tailBoxN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tailBoxN

/-- info: 'TDLean.PureReal.C.zBoxN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zBoxN

/-- info: 'TDLean.PureReal.C.zcertBoxN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zcertBoxN
