/-
  TDLean.Audit.ConstructiveWave648 -- axiom guards for: the continuity data of Turing's bound, supplied (W648).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxTuringUC

/-! ### The continuity data of Turing's bound, supplied (W648)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.bot_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bot_uc

/-- info: 'TDLean.Constructive.Cx.top_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.top_uc

/-- info: 'TDLean.Constructive.Cx.vert_lin_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.vert_lin_uc

/-- info: 'TDLean.Constructive.Cx.hp_uci_ex' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.hp_uci_ex

/-- info: 'TDLean.Constructive.Cx.turing_certify_uc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.turing_certify_uc
