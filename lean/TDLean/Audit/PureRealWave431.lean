/-
  TDLean.Audit.PureRealWave431 -- axiom guards for: PureReal H331 (CTuringUC308).

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.PureReal.CTuringUC308

/-! ### PureReal H331 (CTuringUC308)

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.PureReal.C.bot_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.bot_uc

/-- info: 'TDLean.PureReal.C.top_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.top_uc

/-- info: 'TDLean.PureReal.C.vert_lin_uc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.vert_lin_uc

/-- info: 'TDLean.PureReal.C.hp_uci_ex' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.PureReal.C.hp_uci_ex
