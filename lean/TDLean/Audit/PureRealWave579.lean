/-
  TDLean.Audit.PureRealWave579 -- axiom guards for: PureReal H479 (PRamWeilDemo).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamWeilDemo

/-! ### PureReal H479 (PRamWeilDemo)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.PRamWeilDemoLo' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.PRamWeilDemoLo

/-- info: 'TDLean.PureReal.Ram.PRamWeilDemoHi' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.PRamWeilDemoHi

/-- info: 'TDLean.PureReal.Ram.PRamWeilDemoK' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.PRamWeilDemoK

/-- info: 'TDLean.PureReal.Ram.PRamWeilDemoRho' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.PRamWeilDemoRho

/-- info: 'TDLean.PureReal.Ram.PRamWeilDemo_cert' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.PRamWeilDemo_cert

/-- info: 'TDLean.PureReal.Ram.PRamWeilDemo_psd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.PRamWeilDemo_psd
