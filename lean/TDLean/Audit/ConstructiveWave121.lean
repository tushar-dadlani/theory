/-
  TDLean.Audit.ConstructiveWave121 -- axiom guards for: Constructive ladder --
  a zero-free region sigma >= 1 - c/log^9 t.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxZeroFree

/-! ### Constructive ladder -- the zero-free region

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.lip_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lip_le

/-- info: 'TDLean.Constructive.Cx.logb_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.logb_le

/-- info: 'TDLean.Constructive.Cx.zero_free_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_free_core

/-- info: 'TDLean.Constructive.Cx.zero_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_free

/-- info: 'TDLean.Constructive.Cx.eN1_ge2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.eN1_ge2

/-- info: 'TDLean.Constructive.Cx.zX_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zX_le

/-- info: 'TDLean.Constructive.Cx.a_le_zX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.a_le_zX

/-- info: 'TDLean.Constructive.Cx.zA_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zA_good

/-- info: 'TDLean.Constructive.Cx.zero_free_explicit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.zero_free_explicit

/-- info: 'TDLean.Constructive.Cx.lin_le_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lin_le_pow
