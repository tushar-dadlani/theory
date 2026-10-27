/-
  TDLean.Audit.ConstructiveWave548 -- axiom guards for: W548: F_K(t) as a function of t; its windows are averaged transforms; sign link (Selberg F1).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxFk

/-! ### W548: F_K(t) as a function of t; its windows are averaged transforms; sign link (Selberg F1)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.FKt_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FKt_uci

/-- info: 'TDLean.Constructive.Cx.FKt_resp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FKt_resp

/-- info: 'TDLean.Constructive.Cx.FKt_clamp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FKt_clamp

/-- info: 'TDLean.Constructive.Cx.FKt_shift_uci' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FKt_shift_uci

/-- info: 'TDLean.Constructive.Cx.FKt_win' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FKt_win

/-- info: 'TDLean.Constructive.Cx.FKt_IkP' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FKt_IkP

/-- info: 'TDLean.Constructive.Cx.FKt_Fsum' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.FKt_Fsum

/-- info: 'TDLean.Constructive.Cx.link_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.link_pos

/-- info: 'TDLean.Constructive.Cx.link_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.link_neg

