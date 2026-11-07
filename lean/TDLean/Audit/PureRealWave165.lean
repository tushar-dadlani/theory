/-
  TDLean.Audit.PureRealWave165 -- axiom guards for: PureReal H125 (CThetaQuart).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CThetaQuart

/-! ### PureReal H125 (CThetaQuart)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.q3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q3

/-- info: 'TDLean.PureReal.C.ps3_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ps3_alg

/-- info: 'TDLean.PureReal.C.exp_rem3q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.exp_rem3q

/-- info: 'TDLean.PureReal.C.ofR_sub3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofR_sub3

/-- info: 'TDLean.PureReal.C.q3_ofR_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q3_ofR_alg

/-- info: 'TDLean.PureReal.C.rexp_rem3q' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rexp_rem3q

/-- info: 'TDLean.PureReal.C.pow4_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow4_nonneg

/-- info: 'TDLean.PureReal.C.cube_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cube_nonneg

/-- info: 'TDLean.PureReal.C.pow4_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.pow4_le

/-- info: 'TDLean.PureReal.C.th_quart_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.th_quart_alg

/-- info: 'TDLean.PureReal.C.quartK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quartK

/-- info: 'TDLean.PureReal.C.quartK_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quartK_alg

/-- info: 'TDLean.PureReal.C.quart_rem' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.quart_rem
