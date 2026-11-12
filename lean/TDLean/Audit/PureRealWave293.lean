/-
  TDLean.Audit.PureRealWave293 -- axiom guards for: SV1: the number of sign changes of a finite list (bounds, sublists, variation diminishing, discrete Rolle).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.SignVar

/-! ### SV1: the number of sign changes of a finite list (bounds, sublists, variation diminishing, discrete Rolle)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Sg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Sg

/-- info: 'TDLean.PureReal.Sg.NN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Sg.NN

/-- info: 'TDLean.PureReal.Sg.NP' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Sg.NP

/-- info: 'TDLean.PureReal.Sg.opp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Sg.opp

/-- info: 'TDLean.PureReal.SV.cost' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cost

/-- info: 'TDLean.PureReal.SV.next' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.next

/-- info: 'TDLean.PureReal.SV.cnt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cnt

/-- info: 'TDLean.PureReal.SV.st' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.st

/-- info: 'TDLean.PureReal.SV.V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.V

/-- info: 'TDLean.PureReal.SV.cost_le_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cost_le_one

/-- info: 'TDLean.PureReal.SV.flip' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.flip

/-- info: 'TDLean.PureReal.SV.V_le_cnt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.V_le_cnt

/-- info: 'TDLean.PureReal.SV.cnt_le_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cnt_le_V

/-- info: 'TDLean.PureReal.SV.cnt_le_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cnt_le_length

/-- info: 'TDLean.PureReal.SV.V_cons_le_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.V_cons_le_length

/-- info: 'TDLean.PureReal.SV.opps' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.opps

/-- info: 'TDLean.PureReal.SV.cnt_opp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cnt_opp

/-- info: 'TDLean.PureReal.SV.V_opp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.V_opp

/-- info: 'TDLean.PureReal.SV.cnt_cons_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cnt_cons_ge

/-- info: 'TDLean.PureReal.SV.V_cons_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.V_cons_ge

/-- info: 'TDLean.PureReal.SV.cnt_sublist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cnt_sublist

/-- info: 'TDLean.PureReal.SV.V_sublist' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.V_sublist

/-- info: 'TDLean.PureReal.SV.cnt_append' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.cnt_append

/-- info: 'TDLean.PureReal.SV.V_append_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.V_append_ge

/-- info: 'TDLean.PureReal.SV.V_append_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.V_append_le

/-- info: 'TDLean.PureReal.SV.Btw' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.Btw

/-- info: 'TDLean.PureReal.SV.Avg' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.Avg

/-- info: 'TDLean.PureReal.SV.Run' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.Run

/-- info: 'TDLean.PureReal.SV.avg_cnt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.avg_cnt

/-- info: 'TDLean.PureReal.SV.avg_V0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.avg_V0

/-- info: 'TDLean.PureReal.SV.avg_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.avg_V

/-- info: 'TDLean.PureReal.SV.run_cnt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.run_cnt

/-- info: 'TDLean.PureReal.SV.run_V0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.run_V0

/-- info: 'TDLean.PureReal.SV.run_V' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.SV.run_V
