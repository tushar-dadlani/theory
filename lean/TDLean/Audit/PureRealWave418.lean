/-
  TDLean.Audit.PureRealWave418 -- axiom guards for: PureReal H318 (CGamSideH308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CGamSideH308

/-! ### PureReal H318 (CGamSideH308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.gf_side_h' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.gf_side_h
