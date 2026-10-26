/-
  TDLean.Audit.ConstructiveWave455 -- axiom guards for: W455 (Hardy G6b): the single-beta identity.

  Part of the roll-call in TDLean/Audit.lean (see its header); a separate
  module so that adding it does not re-elaborate the existing guards.
-/
import TDLean.Constructive.CxHardyLam

/-! ### W455 (Hardy G6b): the single-beta identity

Whitespace-lax so the guards do not depend on line wrapping. -/

/-- info: 'TDLean.Constructive.Cx.uci_eBt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.uci_eBt

/-- info: 'TDLean.Constructive.Cx.bot_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.bot_top

/-- info: 'TDLean.Constructive.Cx.intI_close_R' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.intI_close_R

/-- info: 'TDLean.Constructive.Cx.lam_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.lam_shift

