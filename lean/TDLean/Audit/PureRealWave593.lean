/-
  TDLean.Audit.PureRealWave593 -- axiom guards for: move 12, PGauss.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PGauss

/-! ### move 12, PGauss

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.CR.HasH3' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.HasH3

/-- info: 'TDLean.PureReal.CR.hasH3_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.hasH3_le

/-- info: 'TDLean.PureReal.CR.hasH3_unique' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.hasH3_unique

/-- info: 'TDLean.PureReal.CR.hasH3_resp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.hasH3_resp

/-- info: 'TDLean.PureReal.CR.TE_nc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.TE_nc

/-- info: 'TDLean.PureReal.CR.DL_of_TE' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.CR.DL_of_TE

/-- info: 'TDLean.PureReal.DF.dd_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.dd_eq

/-- info: 'TDLean.PureReal.DF.dd_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.dd_lt

/-- info: 'TDLean.PureReal.DF.dd_le' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.dd_le

/-- info: 'TDLean.PureReal.DF.hW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.hW

/-- info: 'TDLean.PureReal.DF.gauss' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.DF.gauss
