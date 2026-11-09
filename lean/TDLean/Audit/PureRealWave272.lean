/-
  TDLean.Audit.PureRealWave272 -- axiom guards for: PureReal H232 (CRSRotate308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CRSRotate308

/-! ### PureReal H232 (CRSRotate308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.zero_lt_mq_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.zero_lt_mq_succ

/-- info: 'TDLean.PureReal.C.rHS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rHS

/-- info: 'TDLean.PureReal.C.rHS_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rHS_bd

/-- info: 'TDLean.PureReal.C.vpiece' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vpiece

/-- info: 'TDLean.PureReal.C.rot_alg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rot_alg

/-- info: 'TDLean.PureReal.C.rpow2_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rpow2_small

/-- info: 'TDLean.PureReal.C.x_re1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.x_re1

/-- info: 'TDLean.PureReal.C.rside_small' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rside_small

/-- info: 'TDLean.PureReal.C.rHS_bottom' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rHS_bottom

/-- info: 'TDLean.PureReal.C.rHS_top' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rHS_top

/-- info: 'TDLean.PureReal.C.hint_rotate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hint_rotate
