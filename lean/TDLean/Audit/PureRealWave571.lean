/-
  TDLean.Audit.PureRealWave571 -- axiom guards for: PureReal H471 (PRamA5b).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamA5b

/-! ### PureReal H471 (PRamA5b)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.a5bGens' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5bGens

/-- info: 'TDLean.PureReal.Ram.a5bN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5bN

/-- info: 'TDLean.PureReal.Ram.a5bM' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5bM

/-- info: 'TDLean.PureReal.Ram.a5b_graphEq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5b_graphEq

/-- info: 'TDLean.PureReal.Ram.a5b_card' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5b_card

/-- info: 'TDLean.PureReal.Ram.a5b_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5b_graph

/-- info: 'TDLean.PureReal.Ram.a5b_M' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5b_M

/-- info: 'TDLean.PureReal.Ram.a5b_psd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5b_psd

/-- info: 'TDLean.PureReal.Ram.a5b_ram' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5b_ram
