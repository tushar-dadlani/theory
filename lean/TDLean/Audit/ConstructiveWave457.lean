/-
  TDLean.Audit.ConstructiveWave457 -- axiom guards for: W457 (Hardy G6d): E near i.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyNearI

/-! ### W457 (Hardy G6d): E near i

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uD_re_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uD_re_ge

/-- info: 'TDLean.Constructive.Cx.uD_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uD_im

/-- info: 'TDLean.Constructive.Cx.uD_wre' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uD_wre

/-- info: 'TDLean.Constructive.Cx.hcos2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hcos2

/-- info: 'TDLean.Constructive.Cx.ET_nearI' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.ET_nearI

