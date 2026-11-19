/-
  TDLean.Audit.ConstructiveWave1045 -- axiom guards for: the reciprocal series of φ and its majorant under λ ≥ 0 (ld_inv, ld_bd); Move 14

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLiInv

/-! ### W1045

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.ldV' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldV

/-- info: 'TDLean.Constructive.Cx.ldD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldD

/-- info: 'TDLean.Constructive.Cx.ldV_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ldV_eq

/-- info: 'TDLean.Constructive.Cx.ld_succ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_succ

/-- info: 'TDLean.Constructive.Cx.ld_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_zero

/-- info: 'TDLean.Constructive.Cx.ld_rec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_rec

/-- info: 'TDLean.Constructive.Cx.liSum_rev' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.liSum_rev

/-- info: 'TDLean.Constructive.Cx.conv_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_comm

/-- info: 'TDLean.Constructive.Cx.lvD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lvD

/-- info: 'TDLean.Constructive.Cx.lv_split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lv_split

/-- info: 'TDLean.Constructive.Cx.conv_leib' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_leib

/-- info: 'TDLean.Constructive.Cx.ld_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_D

/-- info: 'TDLean.Constructive.Cx.lc_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lc_D

/-- info: 'TDLean.Constructive.Cx.conv_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.conv_neg

/-- info: 'TDLean.Constructive.Cx.ld_leib0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_leib0

/-- info: 'TDLean.Constructive.Cx.ld_inv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_inv

/-- info: 'TDLean.Constructive.Cx.lv_sum_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lv_sum_le

/-- info: 'TDLean.Constructive.Cx.ld_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ld_bd
