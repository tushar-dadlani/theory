/-
  TDLean.Audit.ConstructiveWave1013 -- axiom guards for: the archimedean part alone is not positive on PWL(2/5) (arch_neg_P25, arch_not_pos_25); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPlace25

/-! ### W1013

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ge_neg_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_neg_bd

/-- info: 'TDLean.Constructive.Cx.ge_int0_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_int0_lo

/-- info: 'TDLean.Constructive.Cx.w40a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w40a

/-- info: 'TDLean.Constructive.Cx.f40K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f40K

/-- info: 'TDLean.Constructive.Cx.f40' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f40

/-- info: 'TDLean.Constructive.Cx.f40_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f40_pos

/-- info: 'TDLean.Constructive.Cx.f40_posq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f40_posq

/-- info: 'TDLean.Constructive.Cx.f40_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f40_B

/-- info: 'TDLean.Constructive.Cx.f40_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f40_chk

/-- info: 'TDLean.Constructive.Cx.f40_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f40_hi

/-- info: 'TDLean.Constructive.Cx.f40_g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f40_g0

/-- info: 'TDLean.Constructive.Cx.arch_neg_P25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch_neg_P25

/-- info: 'TDLean.Constructive.Cx.arch_not_pos_25' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arch_not_pos_25
