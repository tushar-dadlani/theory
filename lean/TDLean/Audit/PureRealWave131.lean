/-
  TDLean.Audit.PureRealWave131 -- axiom guards for: H91: CStripId.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CStripId

/-! ### H91: CStripId

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.abs_up' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_up

/-- info: 'TDLean.PureReal.C.le_sub_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le_sub_of

/-- info: 'TDLean.PureReal.C.abs_down' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.abs_down

/-- info: 'TDLean.PureReal.C.GoodC' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.GoodC

/-- info: 'TDLean.PureReal.C.ofQ_sub' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofQ_sub

/-- info: 'TDLean.PureReal.C.ofQ_add'' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.ofQ_add'

/-- info: 'TDLean.PureReal.C.add_zero_sid' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.add_zero_sid

/-- info: 'TDLean.PureReal.C.box_FD' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.box_FD

/-- info: 'TDLean.PureReal.C.Hd_param' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.Hd_param

/-- info: 'TDLean.PureReal.C.FD_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.FD_mono

/-- info: 'TDLean.PureReal.C.rr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr

/-- info: 'TDLean.PureReal.C.rr_nonneg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_nonneg

/-- info: 'TDLean.PureReal.C.rr_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_ge

/-- info: 'TDLean.PureReal.C.rr_zero' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_zero

/-- info: 'TDLean.PureReal.C.rr_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.rr_step

/-- info: 'TDLean.PureReal.C.q_mul' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_mul

/-- info: 'TDLean.PureReal.C.q_L64' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_L64

/-- info: 'TDLean.PureReal.C.q_L16' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.q_L16

/-- info: 'TDLean.PureReal.C.cJ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cJ

/-- info: 'TDLean.PureReal.C.cK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cK

/-- info: 'TDLean.PureReal.C.le63' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le63

/-- info: 'TDLean.PureReal.C.cS' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cS

/-- info: 'TDLean.PureReal.C.cM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cM

/-- info: 'TDLean.PureReal.C.le31' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.le31

/-- info: 'TDLean.PureReal.C.c0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.c0
