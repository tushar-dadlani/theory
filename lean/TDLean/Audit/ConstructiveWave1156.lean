/-
  TDLean.Audit.ConstructiveWave1156 -- axiom guards for: kernel-checked certificate blocks, part 10 of 10, mean-zero class at a = 11/25; Move 16 H2

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxOddP1125B10

/-! ### W1156

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.z1125s450_1' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z1125s450_1

/-- info: 'TDLean.Constructive.Cx.z1125s450_0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z1125s450_0

/-- info: 'TDLean.Constructive.Cx.z1125k450' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z1125k450

/-- info: 'TDLean.Constructive.Cx.z1125o450' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z1125o450

/-- info: 'TDLean.Constructive.Cx.z1125c450_0' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.z1125c450_0
