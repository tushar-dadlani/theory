/-
  TDLean.Audit.PureRealWave501 -- axiom guards for: PureReal H401 (PRamPaley).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamPaley

/-! ### PureReal H401 (PRamPaley)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.sqList' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.sqList

/-- info: 'TDLean.PureReal.Ram.isQR' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.isQR

/-- info: 'TDLean.PureReal.Ram.paley' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley

/-- info: 'TDLean.PureReal.Ram.paley13_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley13_graph

/-- info: 'TDLean.PureReal.Ram.paley17_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley17_graph

/-- info: 'TDLean.PureReal.Ram.paley29_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley29_graph

/-- info: 'TDLean.PureReal.Ram.paley37_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley37_graph

/-- info: 'TDLean.PureReal.Ram.paley13_chk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley13_chk

/-- info: 'TDLean.PureReal.Ram.paley17_chk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley17_chk

/-- info: 'TDLean.PureReal.Ram.paley29_chk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley29_chk

/-- info: 'TDLean.PureReal.Ram.paley37_chk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley37_chk

/-- info: 'TDLean.PureReal.Ram.paley13_ram' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley13_ram

/-- info: 'TDLean.PureReal.Ram.paley17_ram' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley17_ram

/-- info: 'TDLean.PureReal.Ram.paley29_ram' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley29_ram

/-- info: 'TDLean.PureReal.Ram.paley37_ram' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.paley37_ram
