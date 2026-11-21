/-
  TDLean.Audit.ConstructiveWave1180 -- axiom guards for: RH indexed by the length of numbers: RH ⇒ the window bound at every integer length, and RH ⇔ the bound on a mesh of centres refining with the length (rh_length_nat, rh_iff_length); Move 18

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLenRH

/-! ### W1180

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.WinAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WinAt

/-- info: 'TDLean.Constructive.Cx.lenQ' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lenQ

/-- info: 'TDLean.Constructive.Cx.lenΩ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lenΩ

/-- info: 'TDLean.Constructive.Cx.len_stable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_stable

/-- info: 'TDLean.Constructive.Cx.len_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_total

/-- info: 'TDLean.Constructive.Cx.lenQ_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lenQ_nonneg

/-- info: 'TDLean.Constructive.Cx.lenQ_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lenQ_le

/-- info: 'TDLean.Constructive.Cx.len_grid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_grid

/-- info: 'TDLean.Constructive.Cx.len_qsh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_qsh

/-- info: 'TDLean.Constructive.Cx.len_of_qsh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_of_qsh

/-- info: 'TDLean.Constructive.Cx.len_dist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_dist

/-- info: 'TDLean.Constructive.Cx.len_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_abs

/-- info: 'TDLean.Constructive.Cx.len_near' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_near

/-- info: 'TDLean.Constructive.Cx.len_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.len_rh

/-- info: 'TDLean.Constructive.Cx.rh_length_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_length_nat

/-- info: 'TDLean.Constructive.Cx.rh_lengthD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_lengthD

/-- info: 'TDLean.Constructive.Cx.rh_iff_lengthD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_lengthD

/-- info: 'TDLean.Constructive.Cx.rh_iff_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.rh_iff_length
