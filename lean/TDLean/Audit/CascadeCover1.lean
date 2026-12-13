/-
  TDLean.Audit.CascadeCover1 -- axiom guards for TDLean.Cascade.CoqCover1
  (unnamed-results wave, agAB). Tier L1 or below (no sorryAx).
-/
import TDLean.Cascade.CoqCover1

/-- info: 'TDLean.Cascade.CoqCover1.delta_self' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.CoqCover1.delta_self

/-- info: 'TDLean.Cascade.CoqCover1.delta_other' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.CoqCover1.delta_other

/-- info: 'TDLean.Cascade.CoqCover1.cohb_S' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Cascade.CoqCover1.cohb_S
