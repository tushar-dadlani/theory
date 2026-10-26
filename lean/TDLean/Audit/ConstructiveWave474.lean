/-
  TDLean.Audit.ConstructiveWave474 -- axiom guards for: W474 (Hardy G7m): exponentials beat polynomials, explicit constants.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyNum

/-! ### W474 (Hardy G7m): exponentials beat polynomials, explicit constants

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.blockK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.blockK

/-- info: 'TDLean.Constructive.Cx.nearBd_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.nearBd_le

/-- info: 'TDLean.Constructive.Cx.cE_K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.cE_K

/-- info: 'TDLean.Constructive.Cx.gw8_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.gw8_le

/-- info: 'TDLean.Constructive.Cx.e8_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.e8_le

/-- info: 'TDLean.Constructive.Cx.errL_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.errL_le

/-- info: 'TDLean.Constructive.Cx.WM_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WM_le

/-- info: 'TDLean.Constructive.Cx.WTT_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.WTT_le

/-- info: 'TDLean.Constructive.Cx.B0_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.B0_low

