/-
  TDLean.Audit.ConstructiveWave466 -- axiom guards for: W466 (Hardy G7e): the kernel integral against Xi, pointwise.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyBX

/-! ### W466 (Hardy G7e): the kernel integral against Xi, pointwise

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.HInt_HlF_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HInt_HlF_bd

/-- info: 'TDLean.Constructive.Cx.bot_y' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bot_y

/-- info: 'TDLean.Constructive.Cx.bot_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bot_win

/-- info: 'TDLean.Constructive.Cx.bot_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bot_neg

/-- info: 'TDLean.Constructive.Cx.bot_abs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bot_abs

