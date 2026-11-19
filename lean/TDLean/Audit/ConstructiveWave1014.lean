/-
  TDLean.Audit.ConstructiveWave1014 -- axiom guards for: the semi-local Weil form; the prime 3 is needed on PWL(3/5) (gwSemi, semi2_not_pos_35); Move 13

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxWeilPlaceS

/-! ### W1014

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.gwPsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwPsum

/-- info: 'TDLean.Constructive.Cx.gwSemi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gwSemi

/-- info: 'TDLean.Constructive.Cx.gWArith_semi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gWArith_semi

/-- info: 'TDLean.Constructive.Cx.ge_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ge_final

/-- info: 'TDLean.Constructive.Cx.specPos_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.specPos_mem

/-- info: 'TDLean.Constructive.Cx.w60a' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.w60a

/-- info: 'TDLean.Constructive.Cx.f60K' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60K

/-- info: 'TDLean.Constructive.Cx.f60' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60

/-- info: 'TDLean.Constructive.Cx.f60_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60_pos

/-- info: 'TDLean.Constructive.Cx.f60_B' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60_B

/-- info: 'TDLean.Constructive.Cx.f60_chk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60_chk

/-- info: 'TDLean.Constructive.Cx.f60_sg1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60_sg1

/-- info: 'TDLean.Constructive.Cx.f60_semi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60_semi

/-- info: 'TDLean.Constructive.Cx.f60I' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60I

/-- info: 'TDLean.Constructive.Cx.f60_in' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60_in

/-- info: 'TDLean.Constructive.Cx.f60_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60_hi

/-- info: 'TDLean.Constructive.Cx.f60_g0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.f60_g0

/-- info: 'TDLean.Constructive.Cx.semi2_neg_P35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.semi2_neg_P35

/-- info: 'TDLean.Constructive.Cx.semi2_not_pos_35' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.semi2_not_pos_35
