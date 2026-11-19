/-
  TDLean.Audit.ConstructiveWave1016 -- axiom guards for: the archimedean part alone is negative on PWL(19/50) (arch_not_pos_1950); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPlace1950

/-! ### W1016

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.w1950a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w1950a

/-- info: 'TDLean.Constructive.Cx.f1950K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f1950K

/-- info: 'TDLean.Constructive.Cx.f1950' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f1950

/-- info: 'TDLean.Constructive.Cx.f1950_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f1950_pos

/-- info: 'TDLean.Constructive.Cx.f1950_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f1950_B

/-- info: 'TDLean.Constructive.Cx.f1950_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f1950_chk

/-- info: 'TDLean.Constructive.Cx.f1950_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f1950_hi

/-- info: 'TDLean.Constructive.Cx.f1950_g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f1950_g0

/-- info: 'TDLean.Constructive.Cx.arch_neg_P1950' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch_neg_P1950

/-- info: 'TDLean.Constructive.Cx.arch_not_pos_1950' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch_not_pos_1950
