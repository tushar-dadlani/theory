/-
  TDLean.Audit.ConstructiveWave183 -- axiom guards for: Constructive ladder --
  the argument along a path: the half-plane lemma and the partition lemma

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxArgSeg

/-- info: 'TDLean.Constructive.Cx.zl1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl1

/-- info: 'TDLean.Constructive.Cx.zl2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl2

/-- info: 'TDLean.Constructive.Cx.zl3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl3

/-- info: 'TDLean.Constructive.Cx.zl4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zl4

/-- info: 'TDLean.Constructive.Cx.HasDerivI.sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HasDerivI.sub

/-- info: 'TDLean.Constructive.Cx.apart_ld' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.apart_ld

/-- info: 'TDLean.Constructive.Cx.exp_Z_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.exp_Z_one

/-- info: 'TDLean.Constructive.Cx.int_chain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.int_chain

/-- info: 'TDLean.Constructive.Cx.q_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_step

/-- info: 'TDLean.Constructive.Cx.pΔ_le_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.pΔ_le_W

/-- info: 'TDLean.Constructive.Cx.abs_pt_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_pt_step

/-- info: 'TDLean.Constructive.Cx.abs_pt_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_pt_one

/-- info: 'TDLean.Constructive.Cx.abs_pt_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.abs_pt_zero

/-- info: 'TDLean.Constructive.Cx.q_quarter' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.q_quarter

/-- info: 'TDLean.Constructive.Cx.arg_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg_half

/-- info: 'TDLean.Constructive.Cx.arg_half_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg_half_im

/-- info: 'TDLean.Constructive.Cx.mono_of_succ' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.mono_of_succ

/-- info: 'TDLean.Constructive.Cx.arg_partition' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.arg_partition
