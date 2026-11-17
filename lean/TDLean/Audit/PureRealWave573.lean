/-
  TDLean.Audit.PureRealWave573 -- axiom guards for: PureReal H473 (PRamIntervalR).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamIntervalR

/-! ### PureReal H473 (PRamIntervalR)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.innerR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.innerR

/-- info: 'TDLean.PureReal.Ram.qfRA' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qfRA

/-- info: 'TDLean.PureReal.Ram.InBoxRowR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.InBoxRowR

/-- info: 'TDLean.PureReal.Ram.InBoxR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.InBoxR

/-- info: 'TDLean.PureReal.Ram.pick' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.pick

/-- info: 'TDLean.PureReal.Ram.selRow' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.selRow

/-- info: 'TDLean.PureReal.Ram.selM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.selM

/-- info: 'TDLean.PureReal.Ram.pick_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.pick_box

/-- info: 'TDLean.PureReal.Ram.selRow_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.selRow_box

/-- info: 'TDLean.PureReal.Ram.selM_box' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.selM_box

/-- info: 'TDLean.PureReal.Ram.term_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.term_real

/-- info: 'TDLean.PureReal.Ram.ofQ_add2' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ofQ_add2

/-- info: 'TDLean.PureReal.Ram.row_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.row_real

/-- info: 'TDLean.PureReal.Ram.mat_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.mat_real

/-- info: 'TDLean.PureReal.Ram.box_psd_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.box_psd_real

/-- info: 'TDLean.PureReal.Ram.exLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.exLo

/-- info: 'TDLean.PureReal.Ram.exHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.exHi

/-- info: 'TDLean.PureReal.Ram.exK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.exK

/-- info: 'TDLean.PureReal.Ram.ex_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ex_cert

/-- info: 'TDLean.PureReal.Ram.ex_box_psd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.ex_box_psd
