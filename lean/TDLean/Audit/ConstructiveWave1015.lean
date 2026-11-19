/-
  TDLean.Audit.ConstructiveWave1015 -- axiom guards for: the prime 5 is needed on PWL(9/10) (semi23_not_pos_910); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPlaceS9

/-! ### W1015

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.w90a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w90a

/-- info: 'TDLean.Constructive.Cx.f90K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90K

/-- info: 'TDLean.Constructive.Cx.f90' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90

/-- info: 'TDLean.Constructive.Cx.f90_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_pos

/-- info: 'TDLean.Constructive.Cx.f90_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_B

/-- info: 'TDLean.Constructive.Cx.f90_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_chk

/-- info: 'TDLean.Constructive.Cx.f90_sg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_sg1

/-- info: 'TDLean.Constructive.Cx.f90_sg2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_sg2

/-- info: 'TDLean.Constructive.Cx.f90_sg3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_sg3

/-- info: 'TDLean.Constructive.Cx.f90_semi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_semi

/-- info: 'TDLean.Constructive.Cx.f90I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90I

/-- info: 'TDLean.Constructive.Cx.f90_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_in

/-- info: 'TDLean.Constructive.Cx.f90_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_hi

/-- info: 'TDLean.Constructive.Cx.f90_g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f90_g0

/-- info: 'TDLean.Constructive.Cx.semi23_neg_P910' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.semi23_neg_P910

/-- info: 'TDLean.Constructive.Cx.semi23_not_pos_910' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.semi23_not_pos_910
