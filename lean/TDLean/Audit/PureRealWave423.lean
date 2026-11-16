/-
  TDLean.Audit.PureRealWave423 -- axiom guards for: PureReal H323 (CTuringInst308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringInst308

/-! ### PureReal H323 (CTuringInst308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.q_neg_lt0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_neg_lt0

/-- info: 'TDLean.PureReal.C.q_neg_lt_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_neg_lt_self

/-- info: 'TDLean.PureReal.C.q_neg_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_neg_add

/-- info: 'TDLean.PureReal.C.q5_le_q3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q5_le_q3

/-- info: 'TDLean.PureReal.C.rHalf' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rHalf

/-- info: 'TDLean.PureReal.C.rLow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rLow

/-- info: 'TDLean.PureReal.C.rHalf_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rHalf_bd

/-- info: 'TDLean.PureReal.C.rLow_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rLow_bd

/-- info: 'TDLean.PureReal.C.tm_sub_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_sub_split

/-- info: 'TDLean.PureReal.C.turing_moment_inst' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.turing_moment_inst
