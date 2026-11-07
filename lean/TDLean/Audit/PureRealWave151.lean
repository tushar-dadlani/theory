/-
  TDLean.Audit.PureRealWave151 -- axiom guards for: H111: CCosFix.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CCosFix

/-! ### H111: CCosFix

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.cs_ev' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cs_ev

/-- info: 'TDLean.PureReal.C.cosC_odd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cosC_odd

/-- info: 'TDLean.PureReal.C.cosT' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cosT

/-- info: 'TDLean.PureReal.C.tys_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tys_step

/-- info: 'TDLean.PureReal.C.tm_two' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.tm_two

/-- info: 'TDLean.PureReal.C.eq_plus' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eq_plus

/-- info: 'TDLean.PureReal.C.eq_minus' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.eq_minus

/-- info: 'TDLean.PureReal.C.cpTl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpTl

/-- info: 'TDLean.PureReal.C.cpTh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpTh

/-- info: 'TDLean.PureReal.C.cpPick' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpPick

/-- info: 'TDLean.PureReal.C.cpPick_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpPick_pos

/-- info: 'TDLean.PureReal.C.cpPick_neg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpPick_neg

/-- info: 'TDLean.PureReal.C.cpStepF' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpStepF

/-- info: 'TDLean.PureReal.C.cpStep' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpStep

/-- info: 'TDLean.PureReal.C.cpStep_succ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpStep_succ

/-- info: 'TDLean.PureReal.C.cpStep_spec' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cpStep_spec

/-- info: 'TDLean.PureReal.C.cos_tail_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cos_tail_le

/-- info: 'TDLean.PureReal.C.two_le_twoK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.two_le_twoK

/-- info: 'TDLean.PureReal.C.cos_lo_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cos_lo_step

/-- info: 'TDLean.PureReal.C.cos_hi_step' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cos_hi_step

/-- info: 'TDLean.PureReal.C.cos1_check' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.cos1_check
