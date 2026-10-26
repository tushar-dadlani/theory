/-
  TDLean.Audit.ConstructiveWave462 -- axiom guards for: W462 (Hardy G6i): the kernel integral is Xi.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyBot

/-! ### W462 (Hardy G6i): the kernel integral is Xi

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.GV_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.GV_eq

/-- info: 'TDLean.Constructive.Cx.HlF_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HlF_eq

/-- info: 'TDLean.Constructive.Cx.HlF_bd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HlF_bd

/-- info: 'TDLean.Constructive.Cx.HlF_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HlF_tail

/-- info: 'TDLean.Constructive.Cx.HT_im_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.HT_im_zero

/-- info: 'TDLean.Constructive.Cx.bot_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bot_re

