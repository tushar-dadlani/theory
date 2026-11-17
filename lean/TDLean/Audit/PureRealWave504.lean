/-
  TDLean.Audit.PureRealWave504 -- axiom guards for: PureReal H404 (PRamPack).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamPack

/-! ### PureReal H404 (PRamPack)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.dz' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.dz

/-- info: 'TDLean.PureReal.Ram.unpackRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.unpackRow

/-- info: 'TDLean.PureReal.Ram.zMat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zMat

/-- info: 'TDLean.PureReal.Ram.unpackMat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.unpackMat
