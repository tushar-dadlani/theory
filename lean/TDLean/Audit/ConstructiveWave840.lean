/-
  TDLean.Audit.ConstructiveWave840 -- axiom guards for: one Ihara factor 1 − λu + qu²: RH ⇔ Ramanujan (ih_rh_iff_ram); Move 9

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxIharaQuad

/-! ### W840

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ihF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihF

/-- info: 'TDLean.Constructive.Cx.ihRH' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihRH

/-- info: 'TDLean.Constructive.Cx.ihRam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihRam

/-- info: 'TDLean.Constructive.Cx.ihRe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihRe

/-- info: 'TDLean.Constructive.Cx.ihIm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihIm

/-- info: 'TDLean.Constructive.Cx.ihF_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihF_re

/-- info: 'TDLean.Constructive.Cx.ihF_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ihF_im

/-- info: 'TDLean.Constructive.Cx.ih_key4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_key4

/-- info: 'TDLean.Constructive.Cx.ih_key1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_key1

/-- info: 'TDLean.Constructive.Cx.ih_sqnn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_sqnn

/-- info: 'TDLean.Constructive.Cx.ih_rh_of_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_rh_of_ram

/-- info: 'TDLean.Constructive.Cx.ih_lt_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_lt_gap

/-- info: 'TDLean.Constructive.Cx.ih_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_root

/-- info: 'TDLean.Constructive.Cx.ih_e1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_e1

/-- info: 'TDLean.Constructive.Cx.ih_zero_of_mul_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_zero_of_mul_apart

/-- info: 'TDLean.Constructive.Cx.ih_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_core

/-- info: 'TDLean.Constructive.Cx.ih_pos_gap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_pos_gap

/-- info: 'TDLean.Constructive.Cx.ih_ram_of_rh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_ram_of_rh

/-- info: 'TDLean.Constructive.Cx.ih_rh_iff_ram' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ih_rh_iff_ram
