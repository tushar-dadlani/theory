/-
  TDLean.Audit.PureRealWave503 -- axiom guards for: PureReal H403 (PRamA5).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamA5

/-! ### PureReal H403 (PRamA5)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.a5Gens' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5Gens

/-- info: 'TDLean.PureReal.Ram.a5N' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5N

/-- info: 'TDLean.PureReal.Ram.a5M' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5M

/-- info: 'TDLean.PureReal.Ram.a5_graphEq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5_graphEq

/-- info: 'TDLean.PureReal.Ram.a5_card' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5_card

/-- info: 'TDLean.PureReal.Ram.a5_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5_graph

/-- info: 'TDLean.PureReal.Ram.a5_M' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5_M

/-- info: 'TDLean.PureReal.Ram.a5_psd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5_psd

/-- info: 'TDLean.PureReal.Ram.a5_ram' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5_ram
