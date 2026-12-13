/-
  TDLean.Audit.ARCCover33 -- axiom guards for TDLean.ARC.CoqCover33
  (unnamed arc-agi results, phase 2). Tier L1 or below (no sorryAx).
-/
import TDLean.ARC.CoqCover33

/-- info: 'TDLean.ARC.CoqCover33.round_trips' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover33.round_trips

/-- info: 'TDLean.ARC.CoqCover33.consistency_defs' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover33.consistency_defs

/-- info: 'TDLean.ARC.CoqCover33.transform_consistent_demo_recovery' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover33.transform_consistent_demo_recovery

/-- info: 'TDLean.ARC.CoqCover33.soundness_lifting_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.ARC.CoqCover33.soundness_lifting_ok
