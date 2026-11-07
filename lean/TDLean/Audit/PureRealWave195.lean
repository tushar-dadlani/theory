/-
  TDLean.Audit.PureRealWave195 -- axiom guards for: PureReal H155 (CArgSide308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CArgSide308

/-! ### PureReal H155 (CArgSide308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.norm_hstep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.norm_hstep

/-- info: 'TDLean.PureReal.C.step_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.step_small

/-- info: 'TDLean.PureReal.C.hp_derivI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hp_derivI

/-- info: 'TDLean.PureReal.C.vi_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vi_alg

/-- info: 'TDLean.PureReal.C.vp_derivI' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vp_derivI
