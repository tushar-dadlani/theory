/-
  TDLean.Audit.ConstructiveWave1382 -- axiom guards for: Good-line window on the bottom edge.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxLExpl14

/-! ### Good-line window on the bottom edge

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.kap_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.kap_one

/-- info: 'TDLean.Constructive.Cx.bwin_eqv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bwin_eqv

/-- info: 'TDLean.Constructive.Cx.bwin_im' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bwin_im

/-- info: 'TDLean.Constructive.Cx.bwin_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bwin_re

/-- info: 'TDLean.Constructive.Cx.bwin_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bwin_norm

/-- info: 'TDLean.Constructive.Cx.bwin_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bwin_ok

/-- info: 'TDLean.Constructive.Cx.lam_good_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_good_bot

/-- info: 'TDLean.Constructive.Cx.lamO_good_bot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lamO_good_bot

