/-
  TDLean.Audit.PureRealWave575 -- axiom guards for: PureReal H475 (PRamIntervalG).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamIntervalG

/-! ### PureReal H475 (PRamIntervalG)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.boxRowG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.boxRowG

/-- info: 'TDLean.PureReal.Ram.penG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.penG

/-- info: 'TDLean.PureReal.Ram.zq_nonneg_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zq_nonneg_of

/-- info: 'TDLean.PureReal.Ram.row_pertG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.row_pertG

/-- info: 'TDLean.PureReal.Ram.boxChkG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.boxChkG

/-- info: 'TDLean.PureReal.Ram.penMG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.penMG

/-- info: 'TDLean.PureReal.Ram.mat_pertG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.mat_pertG

/-- info: 'TDLean.PureReal.Ram.sqV' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqV

/-- info: 'TDLean.PureReal.Ram.penG_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.penG_eq

/-- info: 'TDLean.PureReal.Ram.penMG_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.penMG_eq

/-- info: 'TDLean.PureReal.Ram.rowSumsLe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.rowSumsLe

/-- info: 'TDLean.PureReal.Ram.sqV_sum' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqV_sum

/-- info: 'TDLean.PureReal.Ram.gersh' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.gersh

/-- info: 'TDLean.PureReal.Ram.boxChkG_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.boxChkG_len

/-- info: 'TDLean.PureReal.Ram.sqV_len' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqV_len

/-- info: 'TDLean.PureReal.Ram.certG' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.certG

/-- info: 'TDLean.PureReal.Ram.boxG_psd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.boxG_psd

/-- info: 'TDLean.PureReal.Ram.boxG_psd_real' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.boxG_psd_real
