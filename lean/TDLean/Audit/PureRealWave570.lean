/-
  TDLean.Audit.PureRealWave570 -- axiom guards for: PureReal H470 (PRamNotRam).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.PRamNotRam

/-! ### PureReal H470 (PRamNotRam)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.Ram.zv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.zv

/-- info: 'TDLean.PureReal.Ram.qeqb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qeqb

/-- info: 'TDLean.PureReal.Ram.qltb' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qltb

/-- info: 'TDLean.PureReal.Ram.qeqb_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qeqb_sound

/-- info: 'TDLean.PureReal.Ram.qltb_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.qltb_sound

/-- info: 'TDLean.PureReal.Ram.witChk' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.witChk

/-- info: 'TDLean.PureReal.Ram.notRam_of_witness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.notRam_of_witness

/-- info: 'TDLean.PureReal.Ram.cubeN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.cubeN

/-- info: 'TDLean.PureReal.Ram.cubeW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.cubeW

/-- info: 'TDLean.PureReal.Ram.k4k4N' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.k4k4N

/-- info: 'TDLean.PureReal.Ram.k4k4W' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.k4k4W

/-- info: 'TDLean.PureReal.Ram.c20N' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.c20N

/-- info: 'TDLean.PureReal.Ram.c20W' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.c20W

/-- info: 'TDLean.PureReal.Ram.a5badGens' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5badGens

/-- info: 'TDLean.PureReal.Ram.a5badN' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5badN

/-- info: 'TDLean.PureReal.Ram.a5badW' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5badW

/-- info: 'TDLean.PureReal.Ram.cube_notRam' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.cube_notRam

/-- info: 'TDLean.PureReal.Ram.k4k4_notRam' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.k4k4_notRam

/-- info: 'TDLean.PureReal.Ram.c20_notRam' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.c20_notRam

/-- info: 'TDLean.PureReal.Ram.a5bad_graphEq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5bad_graphEq

/-- info: 'TDLean.PureReal.Ram.a5bad_notRam' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5bad_notRam

/-- info: 'TDLean.PureReal.Ram.cube_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.cube_graph

/-- info: 'TDLean.PureReal.Ram.k4k4_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.k4k4_graph

/-- info: 'TDLean.PureReal.Ram.c20_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.c20_graph

/-- info: 'TDLean.PureReal.Ram.a5bad_graph' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.Ram.a5bad_graph
