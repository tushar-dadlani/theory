/-
  TDLean.Audit.PureRealWave438 -- axiom guards for: PureReal H338 (CSideZeta308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CSideZeta308

/-! ### PureReal H338 (CSideZeta308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.R.ucOn_negF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.R.ucOn_negF

/-- info: 'TDLean.PureReal.C.zp_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zp_alg

/-- info: 'TDLean.PureReal.C.two_q_clamp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_q_clamp

/-- info: 'TDLean.PureReal.C.csidez_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.csidez_re1

/-- info: 'TDLean.PureReal.C.side_two_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.side_two_eqv

/-- info: 'TDLean.PureReal.C.zpart_pt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zpart_pt
